# Signed Gram determinants of a unitary chart with trivial discriminant class

Module: `Langlands.LinearAlgebra.UnitaryTwistedChartNonsplitNorm`, namespace
`Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle`.

This module shows that, for a unitary chart whose discriminant class vanishes, the signed
determinant of every Hermitian Gram matrix of the involution over a nonsplit quadratic
extension `F'(√d)` is a norm from `F'(√d)`. It is the input `hnorm` of
`Langlands.CentralSimple.exists_eq_mul_baseChange_nonsplit` (module
`Langlands.Algebra.CentralSimple.HyperbolicNonsplitLocal`) for the involution of a chart.

Notation.

- `Cocycle F (Fin n)`, `c.Alg` (written `B`), `c.involution : FirstKindInvolution K B`
  (written `τ`), `c.r`, `c.restrictNormal_ne_one`, `c.isUnitary`, `c.restrictNormal_eq`,
  `c.involution_algebraMap` and `c.finrank_alg` are from the module
  `Langlands.LinearAlgebra.UnitaryTwistedChart`; here `K ⊆ F ⊆ M` with `F/K` quadratic and
  separable, `M/K` finite Galois, and `B` is a central simple `F`-algebra of `F`-dimension
  `n²`.
- `c.chartDiscriminantClass : BrauerGroup K` (module
  `Langlands.GroupScheme.Chevalley.MiddleExteriorDescent`) is the discriminant class
  `discriminantClass c.restrictNormal_ne_one c.isUnitary c.action.descentEquiv` of the
  unitary involution `τ`.
- For a field `F'` over `K` in which `d = skewSq K F` is not a square, `nonsplitField K F F'`
  is `F'(√d) = QuadraticAlgebra F' d 0`, `nonsplitAlg K F B F'` is `F'(√d) ⊗_F B`,
  `nonsplitInvolution K F B F' τ` is the involution of `F'(√d) ⊗_F B` corresponding to
  `id ⊗ τ` on `F' ⊗_K B`, and `nonsplitConjHom K F F'` is the conjugation of `F'(√d)`
  (modules `Langlands.Algebra.CentralSimple.LandherrNonsplit` and
  `Langlands.Algebra.CentralSimple.LandherrNonsplitLocal`).
- `Landherr.ct c X = (X.map c)ᵀ` is the conjugate transpose (module
  `Langlands.Algebra.CentralSimple.LandherrHermitianUnitary`).

## Statements

- `eq_algebraMap_re_of_star_eq`: for a field `R` of characteristic zero, `a ∈ R` and
  `z ∈ QuadraticAlgebra R a 0` with `star z = z`, `z = algebraMap R _ z.re`.
- `algebraMap_algebraNorm_eq_mul_star`: for a field `R`, `a ∈ R` and
  `z ∈ QuadraticAlgebra R a 0`, `algebraMap R _ (Algebra.norm R z) = z * star z`.
- `exists_star_mul_eq_det_of_chartDiscriminantClass_eq_zero`. Let `K` have characteristic
  zero and let `c : Cocycle F (Fin (2 * (m + 1)))` satisfy `c.chartDiscriminantClass = 0`.
  Let `F'` be a field of characteristic zero over `K` with `skewSq K F` not a square in
  `F'`. Let `n : ℕ`, let `f : F'(√d) ⊗_F B ≃ₐ[F'(√d)] Matrix (Fin n) (Fin n) F'(√d)`, and let
  `H` be an invertible `n × n` matrix over `F'(√d)` with `ct H = H` and
  `f (nonsplitInvolution K F B F' τ z) = H⁻¹ * ct (f z) * H` for all `z`. Then there is
  `b ∈ F'(√d)` with `star b * b = (-1) ^ (n / 2) * det H`.

## Proofs

**`eq_algebraMap_re_of_star_eq`.** The imaginary part of `star z` is `-z.im`, so
`star z = z` gives `2 * z.im = 0`, hence `z.im = 0` in characteristic zero; the two
components of `z` and `algebraMap R _ z.re` then agree.

**`algebraMap_algebraNorm_eq_mul_star`.** `Algebra.norm R z` is the determinant of
multiplication by `z`, which Mathlib's `QuadraticAlgebra.det_toLinearMap_eq_norm` identifies
with `QuadraticAlgebra.norm z`; Mathlib's `QuadraticAlgebra.algebraMap_norm_eq_mul_star`
finishes.

**`exists_star_mul_eq_det_of_chartDiscriminantClass_eq_zero`.**

1. Comparing `F'(√d)`-dimensions through `f` (`Module.finrank_baseChange`, `c.finrank_alg`,
   `Module.finrank_matrix`) gives `n * n = 2(m + 1) * 2(m + 1)`, so `n = 2(m + 1)` and
   `n / 2 = m + 1`.
2. `z = det H` satisfies `star z = det (ct H) = z`, because the determinant of the transpose
   is the determinant and the conjugation is a ring homomorphism (`RingHom.map_det`). By
   `eq_algebraMap_re_of_star_eq`, `z = algebraMap F' _ z.re`, and `z.re ≠ 0` as `H` is
   invertible. Put `d₀ = (-1) ^ (m + 1) * z.re ∈ F'ˣ`; then
   `algebraMap F' _ d₀ = (-1) ^ (m + 1) * det H`.
3. Apply the Library's `UnitaryDiscriminant.scalarExtension_discriminantClass_eq_zero_iff_norm`
   (module `Langlands.Algebra.UnitaryDiscriminant.HermitianBaseChange`) with base `K`,
   quadratic center `F`, splitting field `M`, local field `F'`, quadratic extension
   `L' = F'(√d)`, the central simple `F`-algebra `B`, its unitary involution `τ` (with the
   nontrivial automorphism `c.r.restrictNormal F` of `F`, `c.isUnitary`), the conjugation of
   `F'(√d)` (`nonsplitConj_ne_one`, compatible with `F` by `nonsplitConj_embedding` and
   `c.restrictNormal_eq`), the unitary involution `nonsplitInvolution K F B F' τ`
   (`nonsplitInvolution_isUnitary`, which restricts to `τ` on `1 ⊗ B` by
   `nonsplitInvolution_equiv` and `FirstKindInvolution.baseChange_tmul`), the splitting
   `c.action.descentEquiv` of `M ⊗_F B`, the chart `f`, the Hermitian matrix `H` and `d₀`.
   It states that `scalarExtension F' (discriminantClass …) = 0` exactly when `d₀` lies in
   the norm subgroup of `F'(√d)/F'`. The left side is the image of
   `c.chartDiscriminantClass = 0` and so vanishes.
4. Hence `d₀ = Algebra.norm F' x` for a unit `x` of `F'(√d)`, and
   `algebraMap_algebraNorm_eq_mul_star` gives
   `star x * x = algebraMap F' _ d₀ = (-1) ^ (m + 1) * det H`.

## Provenance

The norm criterion is the Library's
`UnitaryDiscriminant.scalarExtension_discriminantClass_eq_zero_iff_norm`. The class
`c.chartDiscriminantClass` is the Brauer class of the discriminant algebra `D(B, τ)` of
M.-A. Knus, A. Merkurjev, M. Rost and J.-P. Tignol, *The Book of Involutions*, AMS Colloquium
Publications 44 (1998), §10.E, Definition (10.28) (see the page of the module
`Langlands.Algebra.UnitaryDiscriminant.Class`). The reduction of this module to the criterion
(dimension count, reality of `det H`, the norm of `R(√a)`) is elementary.
