# Kernel and range of `ad x` for a point with nonzero discriminant

Module `Langlands.Endoscopy.LieKernel.WeylLinear`.

Let `L` be a Lie algebra over a field `K`. For `x ∈ L`, `lieDiscriminant K x` (defined in
`Langlands/Endoscopy/Weighted/HyperspecialUnit.lean`) is the determinant of the endomorphism that
`ad x` induces on the quotient `L / ker (ad x)`. This module proves the linear algebra used to
split the Lie algebra at a regular point into its Cartan and the orthogonal complement:

1. `disjoint_ker_range`: if `L` is finite-dimensional and `lieDiscriminant K x ≠ 0`, then
   `ker (ad x)` and `range (ad x)` are disjoint.
2. `isCompl_ker_range`: under the same hypotheses they are complementary,
   `L = ker (ad x) ⊕ range (ad x)`.
3. `lie_mem_range`: if `⁅z, x⁆ = 0`, then `ad z` maps `range (ad x)` into itself.
4. `lieDiscriminant_eq_det`: if `L` is finite-dimensional, `⁅z, x⁆ = 0`, `ker (ad x)` and
   `range (ad x)` are complementary, and `ker (ad z) = ker (ad x)`, then
   `lieDiscriminant K z` is the determinant of the restriction of `ad z` to `range (ad x)`.

For a regular semisimple `x` in the Lie algebra of a reductive group, `ker (ad x)` is the Cartan
subalgebra and `range (ad x)` is the sum of the root spaces; (4) expresses the discriminant
`D(z) = det (ad z | 𝔤 / 𝔱)` of a point `z` of the Cartan as a determinant on the fixed space
`range (ad x)`, which is the form in which it appears as a Jacobian in the Weyl integration
formula: in R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, in
*Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), §7.2,
p. 422, the differential of the orbit map `(T\G) × 𝔱 → 𝔤` at `(1, X)` is
`(Y, Z) ↦ [X, Y] + Z` on `(𝔤/𝔱) × 𝔱`, with determinant `D(X) = det(ad X; 𝔤/𝔱)` (7.2.2).

## Proofs

(1) Since `ad x` kills its kernel, it induces `ad x mod ker` on `L / ker (ad x)`
(`Submodule.mapQ`); its determinant is `lieDiscriminant K x` by definition, so it is invertible
and in particular injective. If `v = ad x w` lies in `ker (ad x)`, then the class of `w` is sent
to `0`, so `w ∈ ker (ad x)` and `v = ad x w = 0`.

(2) By rank–nullity, `dim ker (ad x) + dim range (ad x) = dim L`, so disjointness gives
complementarity (`Submodule.isCompl_iff_disjoint`).

(3) For `v = ⁅x, w⁆`, the Jacobi identity (`leibniz_lie`) gives
`⁅z, ⁅x, w⁆⁆ = ⁅⁅z, x⁆, w⁆ + ⁅x, ⁅z, w⁆⁆ = ⁅x, ⁅z, w⁆⁆`.

(4) Since `ker (ad z) = ker (ad x)` is complementary to `range (ad x)`, the projection
`range (ad x) → L / ker (ad z)` is an isomorphism (`Submodule.quotientEquivOfIsCompl`).
Conjugating `ad z mod ker` by it gives the restriction of `ad z` to `range (ad x)`
(`Submodule.quotientEquivOfIsCompl_apply_mk_right`), and the determinant is invariant under
conjugation (`LinearMap.det_conj`).
