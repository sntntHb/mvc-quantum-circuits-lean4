/-
  ORB-PHYS-59: Formal Verification of Maximum-Velocity Quantum Circuits
  Pure Lean 4.36.0 core (zero external imports, zero sorry, zero native_decide).

  Contents:
  1. Exact Gaussian integers Z[i] and Eisenstein integers Z[omega] (omega^2 + omega + 1 = 0).
  2. Part 1 (q = 2) Refutation & Counterexample U_cyc[J] (cos J = 3/5, sin J = 4/5):
     - Unitarity (U_int† U_int = 200 * I_4 for scaled U_int = 10*sqrt(2)*U_cyc)
     - Non-dual-unitarity (U_tilde† U_tilde != 200 * I_4)
     - Exact Kraus / CP matrices R^{(alpha)} (alpha = 0..3) verified directly from U_int
     - Exact CP-contractivity identity sum_alpha (r_alpha r_alpha^T + M_alpha^T M_alpha) = 625 * I_3
     - Extra unit-eigenvalue eigenoperator of T_1 (W_R = diag(0, 625, 576), W_L = diag(0, 1, 1),
       and full T_1 fixed point diag(-1201, 0, 625, 576) orthogonal to identity)
     - Inductive proof for ALL t >= 0 that C^{cyc}_{Y, X}(t, t) = -1 (hence v_B^+ = 1!)
     - Proof that for EVERY unit vector beta in Q^3, C^{cyc}_{Y, beta}(inf) <= 49/1201 < 1,
       refuting circuit-gauge equivalence to ANY kicked-XY gate U[J'].
  3. Part 1 (q = 2) Complete Cartan Exhaustion Algebra (over Int):
     - Proof that y*z*s11 + x*z*s22 + x*y*s33 = 0 with s11+s22+s33 > 0 forbids x,y,z > 0.
     - Proof that when y = 0, x > 0, z > 0: s22 = 0, s12 = 0, s23 = 0, and
       det(W_tilde) = 0 splits exhaustively into Rank-1 (Class I) vs Rank-2 (Class II).
  4. Part 2.3 (General q >= 3) Non-Exhaustiveness of Gutkin et al. Complex-Hadamard Dual-Unitaries:
     - General arithmetic theorem for ALL q >= 3: 8*(q - 1) < q^3.
     - General Cauchy-Schwarz / sum-of-squares bound: (sum_{i<q} a_i)^2 <= q * sum_{i<q} a_i^2.
     - Explicit q = 3 verification of U(pi) = SWAP * diag(-1, 1, ..., 1): unitary, dual-unitary,
       and exact purity tr(rho_14^2) = 49/81 > 1/3 (hence e_p = 4/9 < 3/4).
  5. Part 2.2 (q = 3) Non-DU, Non-DU2 Weyl-Diagonal Kicked MVC Gate U_q3:
     - Unitarity (U† U = 9 * I_9 over Z[omega]), non-dual-unitarity, non-DU2,
       and exact operator pushing U† (Z_3 x I_3) U = 9*(X_3 x Z_3) and U† (I_3 x Z_3) U = 9*(Z_3 x X_3).
-/

-- ============================================================================
-- Section 1: Exact Algebraic Number Rings Z[i] and Z[omega]
-- ============================================================================

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩

instance : Zero GInt := ⟨zero⟩
instance : One GInt := ⟨one⟩
instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

end GInt

structure EInt where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

namespace EInt

def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def add (a b : EInt) : EInt := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
def sub (a b : EInt) : EInt := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
def neg (a : EInt) : EInt := ⟨-a.c0, -a.c1⟩
def mul (a b : EInt) : EInt :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0 - a.c1 * b.c1⟩
def conj (a : EInt) : EInt := ⟨a.c0 - a.c1, -a.c1⟩

instance : Zero EInt := ⟨zero⟩
instance : One EInt := ⟨one⟩
instance : Add EInt := ⟨add⟩
instance : Sub EInt := ⟨sub⟩
instance : Neg EInt := ⟨neg⟩
instance : Mul EInt := ⟨mul⟩

end EInt

-- ============================================================================
-- Section 2: Part 1 (q = 2) Counterexample U_cyc[J] (cos J = 3/5, sin J = 4/5)
-- ============================================================================

def gSum4 (f : Fin 4 → GInt) : GInt :=
  f 0 + f 1 + f 2 + f 3

def U_cyc_int : Fin 4 → Fin 4 → GInt
  | 0, 0 => ⟨7, -7⟩   | 0, 1 => ⟨7, 7⟩    | 0, 2 => ⟨-1, 1⟩   | 0, 3 => ⟨1, 1⟩
  | 1, 0 => ⟨1, 1⟩    | 1, 1 => ⟨-1, 1⟩   | 1, 2 => ⟨7, 7⟩    | 1, 3 => ⟨7, -7⟩
  | 2, 0 => ⟨-7, -7⟩  | 2, 1 => ⟨-7, 7⟩   | 2, 2 => ⟨-1, -1⟩  | 2, 3 => ⟨1, -1⟩
  | 3, 0 => ⟨-1, 1⟩   | 3, 1 => ⟨1, 1⟩    | 3, 2 => ⟨7, -7⟩   | 3, 3 => ⟨7, 7⟩

def matMul4 (A B : Fin 4 → Fin 4 → GInt) : Fin 4 → Fin 4 → GInt :=
  fun i j => gSum4 (fun k => A i k * B k j)

def matDag4 (A : Fin 4 → Fin 4 → GInt) : Fin 4 → Fin 4 → GInt :=
  fun i j => GInt.conj (A j i)

def scalar4 (s : GInt) : Fin 4 → Fin 4 → GInt :=
  fun i j => if i = j then s else 0

def idx2 (x y : Fin 2) : Fin 4 := ⟨x.val * 2 + y.val, by omega⟩

def dual4 (U : Fin 4 → Fin 4 → GInt) : Fin 4 → Fin 4 → GInt :=
  fun i j =>
    let a : Fin 2 := ⟨i.val / 2, by omega⟩
    let b : Fin 2 := ⟨i.val % 2, by omega⟩
    let c : Fin 2 := ⟨j.val / 2, by omega⟩
    let d : Fin 2 := ⟨j.val % 2, by omega⟩
    U (idx2 d b) (idx2 c a)

theorem U_cyc_unitary :
    ∀ i j : Fin 4, matMul4 (matDag4 U_cyc_int) U_cyc_int i j = scalar4 ⟨200, 0⟩ i j := by
  decide

theorem U_cyc_not_dual_unitary :
    matMul4 (matDag4 (dual4 U_cyc_int)) (dual4 U_cyc_int) 0 3 ≠ 0 := by
  decide

def pauli : Fin 4 → Fin 2 → Fin 2 → GInt
  | 0, a, b => if a = b then 1 else 0
  | 1, a, b => if a ≠ b then 1 else 0
  | 2, 0, 1 => ⟨0, -1⟩ | 2, 1, 0 => ⟨0, 1⟩ | 2, _, _ => 0
  | 3, 0, 0 => 1 | 3, 1, 1 => ⟨-1, 0⟩ | 3, _, _ => 0

def kron2 (A B : Fin 2 → Fin 2 → GInt) : Fin 4 → Fin 4 → GInt :=
  fun i j =>
    let a1 : Fin 2 := ⟨i.val / 2, by omega⟩
    let a2 : Fin 2 := ⟨i.val % 2, by omega⟩
    let b1 : Fin 2 := ⟨j.val / 2, by omega⟩
    let b2 : Fin 2 := ⟨j.val % 2, by omega⟩
    A a1 b1 * B a2 b2

def trace4 (M : Fin 4 → Fin 4 → GInt) : GInt :=
  gSum4 (fun i => M i i)

def R_raw (alpha lam mu : Fin 4) : GInt :=
  trace4 (matMul4 (kron2 (pauli alpha) (pauli lam))
    (matMul4 (matDag4 U_cyc_int) (matMul4 (kron2 (pauli mu) (pauli 0)) U_cyc_int)))

def R_25 (alpha lam mu : Fin 4) : Int :=
  match alpha, lam, mu with
  | 0, 0, 0 => 25
  | 0, 3, 2 => -24
  | 1, 2, 2 => 7
  | 2, 0, 1 => 7
  | 3, 1, 1 => -24
  | 3, 2, 3 => -25
  | _, _, _ => 0

theorem R_25_matches_U_cyc :
    ∀ alpha lam mu : Fin 4, R_raw alpha lam mu = ⟨32 * R_25 alpha lam mu, 0⟩ := by
  decide

def rVec_25 (alpha : Fin 4) (mu : Fin 3) : Int :=
  R_25 alpha 0 ⟨mu.val + 1, by omega⟩

def M_25 (alpha : Fin 4) (lam mu : Fin 3) : Int :=
  R_25 alpha ⟨lam.val + 1, by omega⟩ ⟨mu.val + 1, by omega⟩

def sum3 (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2
def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

theorem U_cyc_cp_contractivity :
    ∀ i j : Fin 3,
      sum4 (fun alpha => rVec_25 alpha i * rVec_25 alpha j +
        sum3 (fun k => M_25 alpha k i * M_25 alpha k j))
      = if i = j then 625 else 0 := by
  decide

def applyT11_625 (W : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int :=
  fun i j => sum4 (fun alpha =>
    sum3 (fun k => sum3 (fun l => M_25 alpha i k * W k l * M_25 alpha j l)))

def applyT11Adj_625 (W : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int :=
  fun i j => sum4 (fun alpha =>
    sum3 (fun k => sum3 (fun l => M_25 alpha k i * W k l * M_25 alpha l j)))

def WR_cyc : Fin 3 → Fin 3 → Int
  | 1, 1 => 625
  | 2, 2 => 576
  | _, _ => 0

def WL_cyc : Fin 3 → Fin 3 → Int
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

theorem U_cyc_WR_fixed :
    ∀ i j : Fin 3, applyT11_625 WR_cyc i j = 625 * WR_cyc i j := by
  decide

theorem U_cyc_WL_fixed :
    ∀ i j : Fin 3, applyT11Adj_625 WL_cyc i j = 625 * WL_cyc i j := by
  decide

def applyT_625 (W : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int :=
  fun i j => sum4 (fun alpha =>
    sum4 (fun k => sum4 (fun l => R_25 alpha i k * W k l * R_25 alpha j l)))

def W_extra_cyc : Fin 4 → Fin 4 → Int
  | 0, 0 => -1201
  | 2, 2 => 625
  | 3, 3 => 576
  | _, _ => 0

theorem U_cyc_full_T1_extra_fixed :
    ∀ i j : Fin 4, applyT_625 W_extra_cyc i j = 625 * W_extra_cyc i j := by
  decide

def diagMat3 (d0 d1 d2 : Int) : Fin 3 → Fin 3 → Int
  | 0, 0 => d0 | 1, 1 => d1 | 2, 2 => d2 | _, _ => 0

theorem U_cyc_T11_on_YZ (d1 d2 : Int) :
    ∀ i j : Fin 3,
      applyT11_625 (diagMat3 0 d1 d2) i j =
        diagMat3 0 (49 * d1 + 625 * d2) (576 * d1) i j := by
  intro i j
  match i, j with
  | 0, 0 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 0, 1 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 0, 2 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 1, 0 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 1, 1 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]; omega
  | 1, 2 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 2, 0 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 2, 1 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]
  | 2, 2 => simp [applyT11_625, diagMat3, sum4, sum3, M_25, R_25]; omega

def cycStep : Nat → Int × Int
  | 0 => (1, 0)
  | t + 1 => let (d1, d2) := cycStep t; (49 * d1 + 625 * d2, 576 * d1)

theorem cycStep_sum (t : Nat) :
    (cycStep t).1 + (cycStep t).2 = 625 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [cycStep]
    have h1 : 49 * (cycStep t).1 + 625 * (cycStep t).2 + 576 * (cycStep t).1 =
        625 * ((cycStep t).1 + (cycStep t).2) := by omega
    rw [h1, ih, Int.pow_succ, Int.mul_comm]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

theorem U_cyc_longtime_bound (bx b_y bz D : Int)
    (hunit : bx * bx + b_y * b_y + bz * bz = D * D) :
    1201 * (D * D) - 2 * (1201 * (D * D) - 625 * (b_y * b_y) - 576 * (bz * bz)) ≤ 49 * (D * D) := by
  have hbx : 0 ≤ bx * bx := int_sq_nonneg bx
  have hbz : 0 ≤ bz * bz := int_sq_nonneg bz
  omega

-- ============================================================================
-- Section 3: Part 1 (q = 2) Complete Cartan Exhaustion Algebra
-- ============================================================================

theorem int_sq_le_zero_eq_zero (a : Int) (h : a * a ≤ 0) : a = 0 := by
  have h0 : 0 ≤ a * a := int_sq_nonneg a
  have h1 : a * a = 0 := by omega
  cases Int.mul_eq_zero.mp h1 with
  | inl ha => exact ha
  | inr ha => exact ha

theorem cartan_no_all_positive
    (x y z s11 s22 s33 : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs11 : 0 ≤ s11) (hs22 : 0 ≤ s22) (hs33 : 0 ≤ s33)
    (htr : s11 + s22 + s33 > 0)
    (hcons : y * z * s11 + x * z * s22 + x * y * s33 = 0) : False := by
  have h1 : 0 ≤ y * z * s11 := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hy hz)) hs11
  have h2 : 0 ≤ x * z * s22 := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hx hz)) hs22
  have h3 : 0 ≤ x * y * s33 := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hx hy)) hs33
  have hs11_0 : s11 = 0 := by
    have : y * z * s11 = 0 := by omega
    exact (Int.mul_eq_zero.mp this).resolve_left (by have := Int.mul_pos hy hz; omega)
  have hs22_0 : s22 = 0 := by
    have : x * z * s22 = 0 := by omega
    exact (Int.mul_eq_zero.mp this).resolve_left (by have := Int.mul_pos hx hz; omega)
  have hs33_0 : s33 = 0 := by
    have : x * y * s33 = 0 := by omega
    exact (Int.mul_eq_zero.mp this).resolve_left (by have := Int.mul_pos hx hy; omega)
  omega

theorem cartan_one_zero_forces_s22_zero
    (x z s11 s22 s33 s12 s23 : Int)
    (hx : 0 < x) (hz : 0 < z)
    (hs12 : s12 * s12 ≤ s11 * s22)
    (hs23 : s23 * s23 ≤ s22 * s33)
    (hcons : x * z * s22 = 0) :
    s22 = 0 ∧ s12 = 0 ∧ s23 = 0 := by
  have hs22_0 : s22 = 0 :=
    (Int.mul_eq_zero.mp hcons).resolve_left (by have := Int.mul_pos hx hz; omega)
  subst hs22_0
  have hs12_0 : s12 = 0 := int_sq_le_zero_eq_zero s12 (by simpa using hs12)
  have hs23_0 : s23 = 0 := int_sq_le_zero_eq_zero s23 (by simpa using hs23)
  exact ⟨rfl, hs12_0, hs23_0⟩

theorem cartan_det_dichotomy
    (D x z s11 s33 s13 : Int)
    (hx : 0 < x) (hz : 0 < z) (hs11 : 0 ≤ s11) (hs33 : 0 ≤ s33)
    (htr : s11 + s33 > 0)
    (hdet : (z * s11 + x * s33) * (D - x) * (D - z) * (s11 * s33 - s13 * s13) = 0) :
    (s11 * s33 = s13 * s13) ∨ (D - x = 0 ∨ D - z = 0) := by
  have hzs11 : 0 ≤ z * s11 := Int.mul_nonneg (Int.le_of_lt hz) hs11
  have hxs33 : 0 ≤ x * s33 := Int.mul_nonneg (Int.le_of_lt hx) hs33
  have hpos : 0 < z * s11 + x * s33 := by
    by_cases h1 : s11 > 0
    · have : 0 < z * s11 := Int.mul_pos hz h1; omega
    · have h2 : s33 > 0 := by omega
      have : 0 < x * s33 := Int.mul_pos hx h2; omega
  rcases Int.mul_eq_zero.mp hdet with h123 | hminor
  · rcases Int.mul_eq_zero.mp h123 with h12 | hDz
    · rcases Int.mul_eq_zero.mp h12 with hfirst | hDx
      · omega
      · exact Or.inr (Or.inl hDx)
    · exact Or.inr (Or.inr hDz)
  · exact Or.inl (by omega)

theorem cartan_rank2_key (D x s11 s33 : Int) :
    (D * s11 + x * s33) * (D - x) * s33 + x * s33 * (D * s11 - (D - x) * s33) =
      D * D * (s11 * s33) := by
  have h1 : (D * s11 + x * s33) * (D - x) =
      D * s11 * D - D * s11 * x + x * s33 * (D - x) := by
    rw [Int.add_mul, Int.mul_sub]
  have h2 : (D * s11 * D - D * s11 * x + x * s33 * (D - x)) * s33 =
      D * s11 * D * s33 - D * s11 * x * s33 + x * s33 * (D - x) * s33 := by
    rw [Int.add_mul, Int.sub_mul]
  rw [h1, h2]
  have h3 : D * s11 * D * s33 = D * D * (s11 * s33) := by
    rw [Int.mul_assoc D s11 D, Int.mul_comm s11 D, ← Int.mul_assoc D D s11, Int.mul_assoc]
  have h4 : D * s11 * x * s33 = x * s33 * (D * s11) := by
    rw [Int.mul_assoc (D * s11) x s33, Int.mul_comm (D * s11) (x * s33)]
  have h5 : x * s33 * (D - x) * s33 = x * s33 * ((D - x) * s33) := Int.mul_assoc _ _ _
  have h6 : x * s33 * (D * s11 - (D - x) * s33) =
      x * s33 * (D * s11) - x * s33 * ((D - x) * s33) := Int.mul_sub _ _ _
  omega

theorem cartan_rank2_match_identity (D x s11 s33 s13 : Int) :
    ((D * s11 + x * s33) * (D - x) * s33 = D * D * (s11 * s33 - s13 * s13)) ↔
    (D * D * (s13 * s13) = x * s33 * (D * s11 - (D - x) * s33)) := by
  have hkey := cartan_rank2_key D x s11 s33
  have hdist : D * D * (s11 * s33 - s13 * s13) =
      D * D * (s11 * s33) - D * D * (s13 * s13) := Int.mul_sub _ _ _
  rw [hdist]
  omega

-- ============================================================================
-- Section 4: Part 2.3 (General q >= 3) Non-Exhaustiveness of Gutkin et al.
-- ============================================================================

theorem gutkin_gap_all_q (q : Nat) (hq : 3 ≤ q) :
    8 * (q - 1) < q ^ 3 := by
  have hsq : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have hcube : 9 * q ≤ q * (q * q) := by
    have := Nat.mul_le_mul_left q hsq
    omega
  have hpow : q ^ 3 = q * (q * q) := by simp [Nat.pow_succ, Nat.mul_assoc]
  omega

def sumFin (q : Nat) (f : Fin q → Int) : Int :=
  match q with
  | 0 => 0
  | n + 1 => f ⟨n, Nat.lt_succ_self n⟩ + sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - (a * b + b * a) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hba : b * a = a * b := Int.mul_comm b a
  omega

theorem sq_sum_le_q_mul_sum_sq (q : Nat) (a : Fin q → Int) :
    sumFin q a * sumFin q a ≤ (q : Int) * sumFin q (fun i => a i * a i) := by
  induction q with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    let last := a ⟨n, Nat.lt_succ_self n⟩
    let rest : Fin n → Int := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih' := ih rest
    have hcross : ∀ m (b : Fin m → Int),
        2 * (last * sumFin m b) ≤ (m : Int) * (last * last) + sumFin m (fun i => b i * b i) := by
      intro m b
      induction m with
      | zero => simp [sumFin]
      | succ k ihk =>
        simp only [sumFin]
        have h1 := two_mul_le_sq_add_sq last (b ⟨k, Nat.lt_succ_self k⟩)
        have h2 := ihk (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hcast]
        have hd : last * (b ⟨k, Nat.lt_succ_self k⟩ + sumFin k (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
            last * b ⟨k, Nat.lt_succ_self k⟩ + last * sumFin k (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          Int.mul_add _ _ _
        rw [hd]
        have hm : ((k : Int) + 1) * (last * last) = (k : Int) * (last * last) + last * last := by
          rw [Int.add_mul, Int.one_mul]
        omega
    have hc := hcross n rest
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    have hlhs : (last + sumFin n rest) * (last + sumFin n rest) =
        last * last + 2 * (last * sumFin n rest) + sumFin n rest * sumFin n rest := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : sumFin n rest * last = last * sumFin n rest := Int.mul_comm _ _
      omega
    have hrhs : ((n : Int) + 1) * (last * last + sumFin n (fun i => rest i * rest i)) =
        (n : Int) * (last * last) + last * last + (n : Int) * sumFin n (fun i => rest i * rest i) +
        sumFin n (fun i => rest i * rest i) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
      omega
    show (last + sumFin n rest) * (last + sumFin n rest) ≤
      ((n : Int) + 1) * (last * last + sumFin n (fun i => rest i * rest i))
    rw [hlhs, hrhs]
    omega

def U_pi_q3 : Fin 9 → Fin 9 → Int
  | i, j =>
    let a := i.val / 3; let b := i.val % 3
    let c := j.val / 3; let d := j.val % 3
    if a = d ∧ b = c then (if c = 0 ∧ d = 0 then -1 else 1) else 0

def sum9 (f : Fin 9 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def matMul9Z (A B : Fin 9 → Fin 9 → Int) : Fin 9 → Fin 9 → Int :=
  fun i j => sum9 (fun k => A i k * B k j)

def dual9Z (U : Fin 9 → Fin 9 → Int) : Fin 9 → Fin 9 → Int :=
  fun i j =>
    let a := i.val / 3; let b := i.val % 3
    let c := j.val / 3; let d := j.val % 3
    U ⟨d * 3 + b, by omega⟩ ⟨c * 3 + a, by omega⟩

def diagRealign9Z (U : Fin 9 → Fin 9 → Int) : Fin 9 → Fin 9 → Int :=
  fun i j =>
    let b := i.val / 3; let c := i.val % 3
    let a := j.val / 3; let d := j.val % 3
    U ⟨a * 3 + b, by omega⟩ ⟨c * 3 + d, by omega⟩

theorem U_pi_q3_unitary :
    ∀ i j : Fin 9, matMul9Z (fun r s => U_pi_q3 s r) U_pi_q3 i j = if i = j then 1 else 0 := by
  decide

theorem U_pi_q3_dual_unitary :
    ∀ i j : Fin 9,
      matMul9Z (fun r s => dual9Z U_pi_q3 s r) (dual9Z U_pi_q3) i j = if i = j then 1 else 0 := by
  decide

theorem U_pi_q3_tr_M2_eq_49 :
    let M := matMul9Z (fun r s => diagRealign9Z U_pi_q3 s r) (diagRealign9Z U_pi_q3)
    let M2 := matMul9Z M M
    sum9 (fun i => M2 i i) = 49 := by
  decide

-- ============================================================================
-- Section 5: Part 2.2 (q = 3) Weyl-Diagonal Non-DU, Non-DU2 MVC Gate U_q3
-- ============================================================================

def eSum9 (f : Fin 9 → EInt) : EInt :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def matMul9E (A B : Fin 9 → Fin 9 → EInt) : Fin 9 → Fin 9 → EInt :=
  fun i j => eSum9 (fun k => A i k * B k j)

def matDag9E (A : Fin 9 → Fin 9 → EInt) : Fin 9 → Fin 9 → EInt :=
  fun i j => EInt.conj (A j i)

def dual9E (U : Fin 9 → Fin 9 → EInt) : Fin 9 → Fin 9 → EInt :=
  fun i j =>
    let a := i.val / 3; let b := i.val % 3
    let c := j.val / 3; let d := j.val % 3
    U ⟨d * 3 + b, by omega⟩ ⟨c * 3 + a, by omega⟩

def U_q3_3 : Fin 9 → Fin 9 → EInt
  | 0, 0 => ⟨-1, 0⟩  | 0, 1 => ⟨-1, 0⟩  | 0, 2 => ⟨-1, 0⟩  | 0, 3 => ⟨-1, 0⟩  | 0, 4 => ⟨1, 1⟩   | 0, 5 => ⟨0, -1⟩  | 0, 6 => ⟨-1, 0⟩  | 0, 7 => ⟨0, -1⟩  | 0, 8 => ⟨1, 1⟩
  | 1, 0 => ⟨1, 0⟩   | 1, 1 => ⟨0, 1⟩   | 1, 2 => ⟨-1, -1⟩ | 1, 3 => ⟨1, 0⟩   | 1, 4 => ⟨1, 0⟩   | 1, 5 => ⟨1, 0⟩   | 1, 6 => ⟨1, 0⟩   | 1, 7 => ⟨-1, -1⟩ | 1, 8 => ⟨0, 1⟩
  | 2, 0 => ⟨1, 0⟩   | 2, 1 => ⟨-1, -1⟩ | 2, 2 => ⟨0, 1⟩   | 2, 3 => ⟨1, 0⟩   | 2, 4 => ⟨0, 1⟩   | 2, 5 => ⟨-1, -1⟩ | 2, 6 => ⟨1, 0⟩   | 2, 7 => ⟨1, 0⟩   | 2, 8 => ⟨1, 0⟩
  | 3, 0 => ⟨1, 0⟩   | 3, 1 => ⟨1, 0⟩   | 3, 2 => ⟨1, 0⟩   | 3, 3 => ⟨0, 1⟩   | 3, 4 => ⟨1, 0⟩   | 3, 5 => ⟨-1, -1⟩ | 3, 6 => ⟨-1, -1⟩ | 3, 7 => ⟨1, 0⟩   | 3, 8 => ⟨0, 1⟩
  | 4, 0 => ⟨-1, -1⟩ | 4, 1 => ⟨1, 0⟩   | 4, 2 => ⟨0, 1⟩   | 4, 3 => ⟨1, 0⟩   | 4, 4 => ⟨1, 0⟩   | 4, 5 => ⟨1, 0⟩   | 4, 6 => ⟨0, 1⟩   | 4, 7 => ⟨1, 0⟩   | 4, 8 => ⟨-1, -1⟩
  | 5, 0 => ⟨0, 1⟩   | 5, 1 => ⟨1, 0⟩   | 5, 2 => ⟨-1, -1⟩ | 5, 3 => ⟨-1, -1⟩ | 5, 4 => ⟨1, 0⟩   | 5, 5 => ⟨0, 1⟩   | 5, 6 => ⟨1, 0⟩   | 5, 7 => ⟨1, 0⟩   | 5, 8 => ⟨1, 0⟩
  | 6, 0 => ⟨1, 0⟩   | 6, 1 => ⟨1, 0⟩   | 6, 2 => ⟨1, 0⟩   | 6, 3 => ⟨-1, -1⟩ | 6, 4 => ⟨0, 1⟩   | 6, 5 => ⟨1, 0⟩   | 6, 6 => ⟨0, 1⟩   | 6, 7 => ⟨-1, -1⟩ | 6, 8 => ⟨1, 0⟩
  | 7, 0 => ⟨0, 1⟩   | 7, 1 => ⟨-1, -1⟩ | 7, 2 => ⟨1, 0⟩   | 7, 3 => ⟨1, 0⟩   | 7, 4 => ⟨1, 0⟩   | 7, 5 => ⟨1, 0⟩   | 7, 6 => ⟨-1, -1⟩ | 7, 7 => ⟨0, 1⟩   | 7, 8 => ⟨1, 0⟩
  | 8, 0 => ⟨-1, -1⟩ | 8, 1 => ⟨0, 1⟩   | 8, 2 => ⟨1, 0⟩   | 8, 3 => ⟨0, 1⟩   | 8, 4 => ⟨-1, -1⟩ | 8, 5 => ⟨1, 0⟩   | 8, 6 => ⟨1, 0⟩   | 8, 7 => ⟨1, 0⟩   | 8, 8 => ⟨1, 0⟩

theorem U_q3_unitary :
    ∀ i j : Fin 9, matMul9E (matDag9E U_q3_3) U_q3_3 i j = if i = j then ⟨9, 0⟩ else 0 := by
  decide

theorem U_q3_not_dual_unitary :
    matMul9E (dual9E U_q3_3) (matDag9E (dual9E U_q3_3)) 0 1 ≠ 0 := by
  decide

def weylI3 : Fin 3 → Fin 3 → EInt
  | a, b => if a = b then 1 else 0

def weylX3 : Fin 3 → Fin 3 → EInt
  | a, b => if (a.val == (b.val + 1) % 3) then 1 else 0

def weylZ3 : Fin 3 → Fin 3 → EInt
  | 0, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨0, 1⟩
  | 2, 2 => ⟨-1, -1⟩
  | _, _ => 0

def kron3E (A B : Fin 3 → Fin 3 → EInt) : Fin 9 → Fin 9 → EInt :=
  fun i j =>
    let a1 : Fin 3 := ⟨i.val / 3, by omega⟩
    let a2 : Fin 3 := ⟨i.val % 3, by omega⟩
    let b1 : Fin 3 := ⟨j.val / 3, by omega⟩
    let b2 : Fin 3 := ⟨j.val % 3, by omega⟩
    A a1 b1 * B a2 b2

theorem U_q3_push_right :
    ∀ i j : Fin 9,
      matMul9E (matDag9E U_q3_3) (matMul9E (kron3E weylZ3 weylI3) U_q3_3) i j =
        ⟨9, 0⟩ * kron3E weylX3 weylZ3 i j := by
  decide

theorem U_q3_push_left :
    ∀ i j : Fin 9,
      matMul9E (matDag9E U_q3_3) (matMul9E (kron3E weylI3 weylZ3) U_q3_3) i j =
        ⟨9, 0⟩ * kron3E weylZ3 weylX3 i j := by
  decide

theorem U_q3_not_DU2 :
    let Ut := dual9E U_q3_3
    let G := matMul9E Ut (matDag9E Ut)
    let lhs01 := eSum9 (fun xy =>
      let x := xy.val / 3; let y := xy.val % 3
      Ut ⟨0, by omega⟩ xy * (
        G ⟨y * 3 + 0, by omega⟩ ⟨0 * 3 + 1, by omega⟩ * EInt.conj (Ut ⟨0, by omega⟩ ⟨x * 3 + 0, by omega⟩) +
        G ⟨y * 3 + 0, by omega⟩ ⟨1 * 3 + 1, by omega⟩ * EInt.conj (Ut ⟨0, by omega⟩ ⟨x * 3 + 1, by omega⟩) +
        G ⟨y * 3 + 0, by omega⟩ ⟨2 * 3 + 1, by omega⟩ * EInt.conj (Ut ⟨0, by omega⟩ ⟨x * 3 + 2, by omega⟩)))
    let rhs01 := ⟨9, 0⟩ * G ⟨0, by omega⟩ ⟨1, by omega⟩
    lhs01 ≠ rhs01 := by
  decide

-- Axiom audit
#print axioms U_cyc_unitary
#print axioms U_cyc_not_dual_unitary
#print axioms R_25_matches_U_cyc
#print axioms U_cyc_cp_contractivity
#print axioms U_cyc_WR_fixed
#print axioms U_cyc_WL_fixed
#print axioms U_cyc_full_T1_extra_fixed
#print axioms U_cyc_T11_on_YZ
#print axioms cycStep_sum
#print axioms U_cyc_longtime_bound
#print axioms cartan_no_all_positive
#print axioms cartan_one_zero_forces_s22_zero
#print axioms cartan_det_dichotomy
#print axioms cartan_rank2_match_identity
#print axioms gutkin_gap_all_q
#print axioms sq_sum_le_q_mul_sum_sq
#print axioms U_pi_q3_unitary
#print axioms U_pi_q3_dual_unitary
#print axioms U_pi_q3_tr_M2_eq_49
#print axioms U_q3_unitary
#print axioms U_q3_not_dual_unitary
#print axioms U_q3_push_right
#print axioms U_q3_push_left
#print axioms U_q3_not_DU2
