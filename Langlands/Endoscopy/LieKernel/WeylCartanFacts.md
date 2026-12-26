# The Cartan and the torus of a regular point

Module `Langlands.Endoscopy.LieKernel.WeylCartanFacts`.

Let `F` be a nonarchimedean local field of characteristic zero, `p` its residue characteristic
(`CharZeroLocalField.residueChar F`), and `G` an affine group scheme over `F`, locally of finite
type. Write `𝔤 = Space G` for its rational Lie algebra with the adjoint action `g • w` of the
rational points, `Cartan G x` for the kernel of `ad x` and `torus G x` for the stabilizer of `x`
in `G(F)`. For a regular point `x` (`Regular G x`) this module proves:

1. `smul_eq_of_mem_cartan`: every `t ∈ torus G x` fixes every `v ∈ Cartan G x`.
2. `exists_scaled_limit`: there are `s ≠ 0` in `F` and `t ∈ torus G x` with
   `(p ^ n)⁻¹ • (t ^ (p ^ n) • w - w) → s • ⁅x, w⁆` as `n → ∞`, for every `w ∈ 𝔤`.
   More generally `exists_scaled_limit_of_mem` gives such `s` and `t` with limit `s • ⁅v, w⁆`
   for any `v ∈ Cartan G x`.
3. `mem_cartan_of_fixed`: a vector fixed by all of `torus G x` lies in `Cartan G x`. With (1),
   the fixed vectors of the torus are exactly the Cartan.
   `mem_torus_iff`: `torus G x` is the pointwise stabilizer of `Cartan G x`.
   `lie_eq_zero_of_mem_cartan`: `Cartan G x` is commutative.
4. `form_cartan_bracket`: for every `P : Pairing G` (a nondegenerate symmetric form invariant
   under `G(F)`), `P.form V ⁅x, w⁆ = 0` for all `V ∈ Cartan G x` and `w ∈ 𝔤`; the Cartan is
   orthogonal to the range of `ad x`.
5. `cartan_eq_iff_torus_eq`: two regular points `x`, `y` have the same Cartan exactly when they
   have the same torus.
6. `isCompl_cartan_range`: `Cartan G x` and the range of `ad x` are complementary
   (`cartan_eq_ker_ad` records that `Cartan G x` is by definition the kernel of `ad x`).
7. `dx_eq_map_add`: for kernel data `P : Kernel G ψ`, the self-dual measure `P.dx` of `𝔤` is
   the image of `P.dZ x ⊗ dQ` under `(V, Y) ↦ V + Y`, where `dQ` is the self-dual measure of the
   range of `ad x` for the restricted pairing.

Without regularity, `mem_torus_smul` and `mem_cartan_smul` describe conjugation:
`t ∈ torus G (g • y) ↔ g⁻¹ * t * g ∈ torus G y` and `v ∈ Cartan G (g • y) ↔ g⁻¹ • v ∈ Cartan G y`.

For a regular semisimple element of the Lie algebra of a reductive group these say that the
centralizer of the element is a Cartan subalgebra, the Lie algebra of the maximal torus that
centralizes the element, and that it is orthogonal to the sum of the root spaces for an
invariant form. The module proves them directly, through the exponential chart of the torus
instead of root decompositions; the orthogonality is the limit argument given for
`form_cartan_bracket` in the section "Fixed vectors and orthogonality" below.

## Exponential chart of the torus

`exists_toralChart` applies the private lemma `RationalLie.TorusChart.stabilizer_chart`
from `Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof` to `Regular G x`.
The stabilizer `torus G x` is commutative and has a `SubgroupExp` chart from an open
additive subgroup of the commutant `Cartan G x`. Its values are Lie exponentials
in the ambient group (`IsLieExponential`).

`smul_mem_cartan` shows that the torus preserves the Cartan: `t • x = x` and the adjoint action
is a Lie algebra automorphism, so `⁅x, t • v⁆ = t • ⁅x, v⁆ = 0`.

## The torus fixes the Cartan

For `t ∈ torus G x` and `v ∈ Cartan G x`, `exists_smul_mem` gives a scalar `s ≠ 0` with `s • v`
and `s • (t • v)` both in the source of the chart (the source is open and contains `0`; a nonzero
scalar small enough exists because `F` is a nontrivially normed field, `exists_ne_zero_mem`). Let
`g` be the chart value at `s • v`, a Lie exponential of `s • v`. Naturality of Lie exponentials
(`Weighted.exponentialNaturality`) makes `t g t⁻¹` a Lie exponential of `t • (s • v)`; the torus is
commutative, so `t g t⁻¹ = g`. Lie exponentials are unique
(`CartanExponentialProof.lieExponential_unique`), so `g` is also the chart value at
`s • (t • v)`; injectivity of the chart gives `s • v = s • (t • v)`, hence `t • v = v`.

## The scaled limit

`matrix_scaled_limit`: for a square matrix `M` over `F` and every sufficiently small `s`, every
sum `Y` of the exponential series of `s • M` satisfies `(p ^ n)⁻¹ • (Y ^ (p ^ n) - 1) → s • M`.
The proof passes to continuous linear maps through the algebra map `N ↦ toLin' N` and applies the
local exponential chart `LocalExp.forward_chart`, which gives this limit for operators near `0`.

`OrbitMeasuresProof.coord_smul` and `coord_bracket` express the adjoint action and `ad y` in the natural finite Lie
coordinates `Lie.coordinateEquiv (Lie.finiteCoordinates G) F`: the action of `g` is
multiplication by the matrix of `g` in the coordinate adjoint representation
`Lie.adjointRepresentation`, and `ad y` is multiplication by the differential of that
representation at `y` (`Lie.adjointKernelDifferential_mulVec_base`). `coord_scaled` combines
them for `q • (g ^ k • w - w)`, and `tendsto_of_matrix` transports a limit of the matrices
`q n • (M_g ^ k n - 1)` to the differential at `y` into the limit
`q n • (g ^ k n • w - w) → ⁅y, w⁆`, the coordinate map being a homeomorphism for the module
topologies.

`exists_scaled_limit`: `x ∈ Cartan G x`, and the source of the chart is open, so
`exists_ne_zero_mem` gives `s ≠ 0` with `s • x` in the source and with the matrix limit of
`matrix_scaled_limit` for the differential at `x`. The chart value `g` at `s • x` lies in the torus
and is a Lie exponential of `s • x`: its matrix in the coordinate adjoint representation is a sum
of the exponential series of the differential at `s • x`, which is `s` times the differential at
`x`. So the matrices of `g ^ (p ^ n)` satisfy the hypothesis of `tendsto_of_matrix` with
`y = s • x`, and `⁅s • x, w⁆ = s • ⁅x, w⁆`.

## Fixed vectors and orthogonality

`mem_cartan_of_fixed`: take `s` and `t` from `exists_scaled_limit`. If every element of the torus
fixes `v`, every term of the sequence for `w = v` is `0`, so `s • ⁅x, v⁆ = 0` (limits are unique,
`𝔤` being Hausdorff by `CartanExponentialProof.lie_top`), and `s ≠ 0` gives `⁅x, v⁆ = 0`.

`exists_scaled_limit_of_mem` is the same argument with `v ∈ Cartan G x` in place of `x`; and
`exists_scaled_limit` is the case `v = x`. For `v, w ∈ Cartan G x`, the torus fixes `w` by (1),
so the same uniqueness of limits gives `⁅v, w⁆ = 0` (`lie_eq_zero_of_mem_cartan`).
`mem_torus_iff`: the torus fixes its Cartan by (1), and an element fixing the Cartan fixes
`x ∈ Cartan G x`.

`form_cartan_bracket`: for `V ∈ Cartan G x`, invariance of the form and (1) give
`P.form V (t ^ k • w) = P.form (t ^ k • V) (t ^ k • w) = P.form V w`, so `P.form V` vanishes on
every term of the sequence. The linear form `P.form V` is continuous for the module topology, so
`P.form V (s • ⁅x, w⁆) = 0`, and `s ≠ 0` gives the claim.

## Conjugation and the splitting of the Lie algebra

`mem_torus_smul` is the computation `(g⁻¹ * t * g) • y = g⁻¹ • t • g • y`, and `mem_cartan_smul`
applies the Lie algebra automorphism `conjugation G g⁻¹`, which carries `⁅g • y, v⁆` to
`⁅y, g⁻¹ • v⁆` and is injective.

`cartan_eq_iff_torus_eq`: if the Cartans agree, the tori agree because each torus is the
pointwise stabilizer of its Cartan (`mem_torus_iff`). If the tori agree, a vector of
`Cartan G y` is fixed by `torus G y = torus G x` by (1), hence lies in `Cartan G x` by
`mem_cartan_of_fixed`, and symmetrically.

`isCompl_cartan_range` is `WeylLinear.isCompl_ker_range` (module
`Langlands.Endoscopy.LieKernel.WeylLinear`), applied with the nonzero discriminant that is the
first part of `Regular G x`.

`dx_eq_map_add` is `WeylSplit.map_add_prod` (module `Langlands.Endoscopy.LieKernel.WeylSplit`)
for the invariant pairing, the complementary subspaces of `isCompl_cartan_range`, and the
orthogonality `form_cartan_bracket`. The measure `P.dZ x` is by definition the self-dual measure
of the pairing restricted to `Cartan G x`.
