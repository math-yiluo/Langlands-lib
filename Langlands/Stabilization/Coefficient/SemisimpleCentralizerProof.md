# Proof of the semisimple centralizer statement

The module `Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof` proves
`Langlands.Stabilization.Coefficient.SemisimpleCentralizerStatement` as the theorem
`semisimpleCentralizer`. Let `H ≤ GL_n(ℂ)` be Zariski closed (`StandardModel.Algebraic`),
connected, and without nontrivial normal subgroups of unipotent matrices; let `s ∈ H` be
semisimple, and let `C` be the subgroup whose underlying set is the connected component of `1`
in the centralizer `Z_H(s)`. Then `C` is Zariski closed and has no nontrivial normal subgroup of
unipotent matrices.

The proof does not use the structure theory of reductive groups. It moves `H` and `s` by one
conjugation `g ↦ c g c⁻¹` so that both the conjugated group and its centralizer of `c s c⁻¹` are
stable under conjugate transpose, and then uses the facts that such groups have polynomially
defined identity components and are completely reducible.

## Auxiliary results

- `exists_eval_conj` and `isPolynomiallyDefined_of_conj`: a conjugate of a polynomially defined
  subgroup (`Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`) is polynomially
  defined.
- `exists_entry_polynomial`: a polynomial in the entries and the inverse entries, multiplied by
  a power of the determinant, agrees on `GL_ι(ℂ)` with a polynomial in the entries alone. The
  inverse entries are the entries of the adjugate divided by the determinant
  (`adjugate_apply_eq`, with the determinant and adjugate polynomials `detPoly`, `adjPoly`).
- `algebraic_of_isPolynomiallyDefined` and `isPolynomiallyDefined_of_algebraic`: for subgroups
  of `GL_n(ℂ)`, `StandardModel.Algebraic` (zero sets of polynomials in the entries) and
  `IsPolynomiallyDefined` (zero sets of polynomials in the entries and the inverse entries)
  agree. The first direction multiplies by a power of the determinant, which does not vanish.
- `hasStableComplements_of_star_mem`: a subgroup of `GL_m(ℂ)` stable under conjugate transpose
  has `Langlands.Stabilization.Elliptic.DualModelConstruction.HasStableComplements`: the
  orthogonal complement of a stable subspace for the standard Hermitian inner product of
  `EuclideanSpace ℂ (Fin m)` is stable.
- `star_mem_identityComponent`: the identity component of a subgroup stable under conjugate
  transpose is stable under conjugate transpose.

## Proof of `semisimpleCentralizer`

1. `H` is polynomially defined and closed
   (`Langlands.Group.Mostow.isClosed_of_isPolynomiallyDefined`), and its Lie algebra is a
   complex subspace (`Langlands.Endoscopy.Data.smul_I_mem_lieSubmodule`).
2. Finite-order replacement
   (`Langlands.Endoscopy.Data.OutKernel.exists_finiteOrder_replacement`): there is `d₀` of
   finite order whose conjugation action on matrices is a complex polynomial in that of `s`,
   and a matrix commutes with `d₀` exactly when it commutes with `s`. Conjugation by `d₀`
   preserves the Lie algebra of `H`, hence preserves the connected group `H`
   (`Langlands.Endoscopy.Data.OutKernel.conjLin_mem_of_sum`,
   `Langlands.Endoscopy.Data.OutKernel.conj_mem_of_conjLin_mem`).
3. Mostow's theorem `Langlands.Group.Mostow.exists_conj_star_mem` gives `x₀` such that
   `G₁ = x₀ H x₀⁻¹` is stable under conjugate transpose; `G₁` is polynomially defined.
4. `Langlands.Endoscopy.Data.exists_normalizer_conj_unitary` gives `b` normalizing `G₁` with
   `d = b⁻¹ x₀ d₀ x₀⁻¹ b` unitary. Put `c = b⁻¹ x₀`; then `g ∈ G₁ ↔ c⁻¹ g c ∈ H`, and a matrix
   commutes with `s₂ = c s c⁻¹` exactly when it commutes with `d`
   (`Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof.commute_conj_iff`).
5. Let `Z = G₁ ∩ Z(s₂)`. It is the conjugate by `c` of `Z_H(s)`. It is polynomially defined
   (`Langlands.Stabilization.Elliptic.OutFiniteTorus.isPolynomiallyDefined_inf`,
   `Langlands.Endoscopy.Data.OutKernel.isPolynomiallyDefined_centralizer`). It is stable under
   conjugate transpose: if `g` commutes with the unitary `d`, then `gᴴ` commutes with
   `dᴴ = d⁻¹`, hence with `d`. By
   `Langlands.Group.SelfAdjointIdentityComponent.isPolynomiallyDefined_identityComponent`, the
   identity component `Z°` is polynomially defined.
6. The homeomorphism `g ↦ c g c⁻¹` maps `Z_H(s)` onto `Z` and `1` to `1`, so it maps `C` onto
   `Z°`. Hence `C = c⁻¹ Z° c` is polynomially defined, and so Zariski closed.
7. Let `M` be a normal subgroup of `C` of unipotent matrices. Its conjugate `M' = c M c⁻¹` lies
   in `Z°`, is normalized by `Z°`, and consists of unipotent matrices. `Z°` is stable under
   conjugate transpose, so it has stable complements, and
   `Langlands.Stabilization.Elliptic.DualModelConstruction.eq_one_of_unipotent_normalized`
   gives `M' = 1`, hence `M = ⊥`.

## Sources

Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), Theorem 7.1, is the conjugation in
step 3. The statement itself follows Borel, *Lie Groups and Linear Algebraic Groups*, §3.5, and
Conrad, *Reductive group schemes*, Theorem 1.1.19, as described in the Markdown page of
`Langlands.Stabilization.Coefficient.SemisimpleCentralizer`; the proof here takes the
self-adjoint route instead.
