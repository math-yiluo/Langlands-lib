# Invertible minors, Schur complements and split cokernels of matrices

Module `Langlands.Cohomology.ArtinComparison.MatrixRankSplitting`, namespace
`Langlands.Cohomology.ArtinComparison`. It collects elementary linear algebra used to show that
the cokernel of a matrix is free when the matrix has constant rank near a point. The results are
standard facts about ranks, minors and Schur complements. No literature source is followed.

## Over a field

- `exists_linearIndependent_row_submatrix`: a matrix of rank `r` has `r` linearly independent
  rows. The proof uses Mathlib's `exists_linearIndependent'` and
  `Matrix.rank_eq_finrank_span_row`.
- `exists_isUnit_det_submatrix`: a matrix `M` of rank `r` has an invertible `r × r` minor
  `M_{ρκ}` with injective row selection `ρ`. Choose independent rows, then independent columns
  of the resulting `r × K` matrix. A square matrix with independent rows is invertible
  (`Matrix.linearIndependent_row_iff_isUnit`). `exists_rank_eq_isUnit_det_submatrix` is the
  same statement with the size given as a separate natural number.
- `eq_mul_inv_mul_of_rank_le`: let `M` have rank at most `r`, and let the minor
  `B = M_{ρκ}` be invertible. Then `M = M_{·κ} B⁻¹ M_{ρ·}`.
  Proof. The columns `M_{·κ}` span a space of dimension `r`, contained in the column space of
  `M`, so the two column spaces agree. Hence `M = M_{·κ} C` for some matrix `C`. Restricting
  to the rows `ρ` gives `M_{ρ·} = B C`, so `C = B⁻¹ M_{ρ·}`.

## Over a commutative ring

- `exists_splitting_of_eq_mul_inv_mul`: let `e : Fin r ⊕ Fin d ≃ I` and `ρ = e ∘ Sum.inl`, and
  suppose the minor `B = Φ_{ρκ}` is invertible and `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`. Then there are
  matrices `P`, `Sg`, `Tm` with `P Φ = 0`, `P Sg = 1` and `Sg P + Φ Tm = 1`.
  Explicitly, put `Pr = Φ_{·κ} B⁻¹ E_ρ`, where `E_ρ` selects the rows `ρ`. Then
  `P = E_ι (1 - Pr)` with `ι = e ∘ Sum.inr`, `Sg = E_ιᵀ` and `Tm = E_κᵀ B⁻¹ E_ρ`. The identities
  follow from `E_ιᵀ E_ι + E_ρᵀ E_ρ = 1`, `E_ρ E_ιᵀ = 0` and `E_ρ Pr = E_ρ`.
- `schurDefect Φ ρ κ` is the matrix `det(B) Φ - Φ_{·κ} adj(B) Φ_{ρ·}` for `B = Φ_{ρκ}`. It
  commutes with ring homomorphisms (`schurDefect_map`).
- `schurDefect_eq_zero_of_rank_le`: over a field, the defect vanishes when the rank is at most
  `r` and `B` is invertible.
- `eq_mul_inv_mul_of_schurDefect_eq_zero`: if the defect vanishes and `det B` is a unit, then
  `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`.

The defect is a matrix of polynomial expressions in the entries. This is what lets pointwise
information, obtained at complex points, be turned into an identity of regular functions.
