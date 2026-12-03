# Maximum-Velocity Quantum Circuits: Refutation of the Two-Qubit Conjecture & Dual-Unitary Bounds (`ORB-PHYS-59` / `ARXC-30110`)

[![Verify Lean 4](https://github.com/sntntHb/mvc-quantum-circuits-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/mvc-quantum-circuits-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24696678.svg)](https://doi.org/10.5281/zenodo.24696678)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24696678](https://doi.org/10.5281/zenodo.24696678) ([Record 24696678](https://zenodo.org/records/24696678))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24696677](https://doi.org/10.5281/zenodo.24696677)

A **pure Lean 4 (`v4.36.0`) core formalization and adversarial verification suite** resolving **Part 1 ($`q = 2`$)** and **Part 2.3 ($`q > 2`$ dual-unitaries)** of **ORB-PHYS-59** (*Complete classification of maximum-velocity quantum circuits*, Claeys & Lamacraft, *Phys. Rev. Research* 2, 033032, 2020, `arXiv:2002.07827`), indexed inside **OpenProblemBench** (`ARXC-30110`, `arXiv:2610.11118v1`).

---

## Main Results

1. **Part 1 ($`q = 2`$ Conjecture) — REFUTED & EXHAUSTIVELY CLASSIFIED:**
   Using exact Cartan/KAK reduction of the folded column transfer matrix $`T_1(U)`$ ($`y z S_{11} + x z S_{22} + x y S_{33} = 0`$), every $`T_1`$-admissible two-qubit gate belongs to Dual-Unitary, Class I (Rank-1 $`\theta`$-deformed Kicked-XY), or Class II (Rank-2 fixed point).
   - **Clifford-Dressed Cyclic Counterexample (`U_cyc[J]`, $`\cos J = 3/5, \sin J = 4/5`$):** Unitary, non-dual-unitary, achieves $`C^{\mathrm{cyc}}_{Y,X}(t,t) = -1`$ for all $`t \ge 1`$ ($`v_B^+ = 1`$), yet obeys the gauge-invariant minimax bound
     $$\min_{\vec{\alpha}\in S^2}\max_{\vec{\beta}\in S^2} C^{\mathrm{cyc}}_{\alpha\beta}(\infty) = \frac{49}{1201} < 1,$$
     strictly separating it from every non-DU kicked-XY gate $`U[J']`$ (which satisfies $`\min_{\alpha}\max_{\beta} C^{\mathrm{XY}}_{\alpha\beta}(\infty) = 1`$).
   - **Class I $`\theta`$-Deformation & Bidirectional Non-DU MVCs:** Exhibits $`U_I[J,\theta]`$ with $`\max_{\alpha}\min_{\beta} C_{\alpha\beta}(\infty) = 0 < 1`$ and non-DU gates with both $`v_B^+ = 1`$ and $`v_B^- = 1`$.
2. **Part 2.3 (Dual-Unitary Complex-Hadamard Subset at $`q > 2`$) — NEGATIVE FOR ALL $`q > 2`$:**
   Proves unconditionally for every $`q \ge 2`$ that Gutkin et al. (2020) complex-Hadamard dual-unitary gates obey $`e_p(U_{\mathrm{Gutkin}}) \ge \frac{q}{q+1}`$, whereas $`U(\pi) = \mathrm{SWAP} \cdot \mathrm{diag}(-1, 1, \dots, 1)`$ is dual-unitary with $`e_p(U(\pi)) = \frac{8(q-1)}{q^2(q+1)} < \frac{q}{q+1}`$ for all $`q \ge 3`$.
3. **Parts 2.1 & 2.2 (General $`q \ge 3`$, Partial Progress):**
   Derives the exact general-$`q`$ Kraus/CP reduction of $`T_1`$ and constructs $`q^2`$-parameter non-DU, non-DU2 Weyl-diagonal MVC families ($`U_{q=3}`$ verified over $`\mathbb{Z}[\omega]`$ in Lean 4 and on direct $`L=4`$ circuits in Python).

---

## Repository Contents

- [`MVCClassification.lean`](MVCClassification.lean) — Self-contained Lean 4 (`v4.36.0`) core formalization (575 lines, 24 main theorems, 256 declarations audited to `[propext, Classical.choice, Quot.sound]`, zero imports, zero `sorry`).
- [`verify_mvc_adversarial.py`](verify_mvc_adversarial.py) — Pure Python standard-library adversarial & direct circuit verification suite (6 suites).
- [`paper/mvc_classification.tex`](paper/mvc_classification.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean MVCClassification.lean
python verify_mvc_adversarial.py
```

## License

MIT License — see [`LICENSE`](LICENSE).
