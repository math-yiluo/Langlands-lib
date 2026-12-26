# The orbit decomposition of the self-dual measure on one Cartan

Module `Langlands.Endoscopy.LieKernel.WeylConcrete`.

Let `F` be a nonarchimedean local field of characteristic zero and `G` an affine group scheme
over `F`, locally of finite type, with rational Lie algebra `𝔤 = Space G` and rational points
`G(F)` acting on `𝔤` by the adjoint action `g • X`. For kernel data `P : Kernel G ψ`, the
self-dual measure of the invariant pairing is `P.dx`, the self-dual measure of the pairing
restricted to the Cartan `𝔱 = Cartan G x` (the kernel of `ad x`) is `P.dZ x`, and for regular `x`
the torus `T = torus G x` (the stabilizer of `x`) carries a Haar measure
`(P.measures x hx).dh` and the quotient `T \ G(F)` a compatible measure
`(P.measures x hx).ν`. A normalization `N : P.Normalization` gives constants `N.a > 0` and
`N.b x > 0` comparing `N.a • P.dx` with Haar measure on `G(F)` and `N.b x • P.dZ x` with the
torus measure through the exponential near `0`.

The main result, `map_orbit_cartan`, is the local form of the Weyl integration formula on one
Cartan: the orbit map `(z, T g) ↦ g⁻¹ • z` carries the measure
`(N.b x / N.a) · |D(z)| dz ⊗ ν`, restricted to the points `z ∈ 𝔱` whose Cartan is `𝔱`, to
`weylOrder G x` times `P.dx` restricted to the image. Here `|D(z)|` is
`lieDiscriminantFactor F z ^ 2`, the normalized absolute value of the discriminant (the
determinant of `ad z` on `𝔤 / 𝔤_z`). This is the computation behind the Weyl integration formula
for Lie algebras in R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie
algebras*, in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4
(2005): the orbit map `β` of (7.2.1) has Jacobian `D(X)` (7.2.2), p. 422, and over its regular
image it has `|W_T|` preimages in `(T\G) × 𝔱_reg` (§7.6, p. 423). Here the measures are the
self-dual ones of `P`, which is why the constant `N.b x / N.a` appears. The module assembles the
abstract chart results of `WeylOrbitChart` with the exponential chart of
`AmbientExponentialProof.exists_chart`.

## Statements

Abstract part. `F` is a nontrivially normed ultrametric proper field of characteristic zero,
`A` a complete normed `F`-algebra, `Y` a finite-dimensional ultrametric normed space, `G` a
topological group, `i : Y →L[F] A` an embedding, `ρ : G →* A`, and `e` a partial homeomorphism
from `Y` to `G` with `0` in its source, `e 0 = 1` and `ρ (e y) = exp (i y)` on its source.

- `haar_chart`: for Haar measures `dg` on `G` and `dX` on `Y`, if
  `dg (e '' W) = a · dX W` for all open `W ∋ 0` in a neighbourhood of `0`, then there is a
  neighbourhood `U ⊆ source e` of `0` with `dg (e '' W) = a · dX W` for every open `W ⊆ U`.
- `injective_near`: let `Y = 𝔱 ⊕ 𝔮` and `H ≤ G`, and suppose that for every neighbourhood `V`
  of `0` in `𝔱` the elements of `H` near `1` are `e v` with `v ∈ V`. Then there is `ε > 0` such
  that `w, w' ∈ 𝔮` with `‖w‖, ‖w'‖ < ε` and `e w' * (e w)⁻¹ ∈ H` are equal.

Concrete part, for `F`, `G` as above.

- `dx_map_smul`: `P.dx` is invariant under the adjoint action of every `g ∈ G(F)`.
- `kernelDifferential_smul`: the differential `dρ` of a matrix representation satisfies
  `dρ (g • X) = ρ(g) dρ(X) ρ(g⁻¹)`.
- `lie_point_eq_zero`: `⁅z, x⁆ = 0` for `z ∈ Cartan G x`.
- `adRange x`: the linear map `z ↦ ad z` restricted to the range `𝔮` of `ad x`, from
  `Cartan G x` to the endomorphisms of `𝔮`; `adRange_apply` computes it.
- `lieDiscriminant_eq_det_adRange`: for regular `x` and `z ∈ 𝔱` with `Cartan G z = 𝔱`,
  `lieDiscriminant F z = det (adRange x z)`, and `adRange x z` is injective.
- `exists_adRange_equiv`: for such `z`, `lieDiscriminantFactor F z > 0`, and there is a linear
  automorphism `D` of `𝔮` with `D w = ⁅z, w⁆` such that `m.map D = |D(z)|⁻¹ • m` for every Haar
  measure `m` on `𝔮`.
- `eventually_lieDiscriminantFactor_eq`: for regular `x` and `z₀ ∈ 𝔱` with `Cartan G z₀ = 𝔱`,
  `lieDiscriminantFactor F` is constant on a neighbourhood of `z₀` in `𝔱`.
- `isAddHaarMeasure_dZ_dQ`: for regular `x`, `P.dZ x` and the self-dual measure of the pairing
  restricted to `𝔮` are Haar measures.
- `torus_chart`: for regular `x` there are a neighbourhood `U` of `0` in `𝔱` and a map
  `f : 𝔱 → T`, continuous on `U`, with `f v` a Lie exponential of `v` on `U`, with
  `dh (f '' W) = N.b x · P.dZ x W` for open `W ⊆ U`, and such that for every neighbourhood `V`
  of `0` the elements of `T` near `1` are Lie exponentials of elements of `V`.
- `cartanDensity N x`: the function on `𝔱` equal to `(N.b x / N.a) · |D(z)|` (as a
  nonnegative real) where `Cartan G z = 𝔱`, and to `0` elsewhere.
- `measurable_cartanDensity`: it is measurable.
- `map_orbit_cartan`: for regular `x` with `0 < weylOrder G x`, the image of
  `(cartanDensity N x · P.dZ x) ⊗ ν` under `WeylFibres.orb` (`(z, T g) ↦ g⁻¹ • z`) is
  `weylOrder G x • P.dx` restricted to the image of `WeylFibres.generic x × T \ G(F)`.

## Proofs

`haar_chart`. `Tempered.exponentialLeftHaar`, applied to the closed unit ball as an open
subgroup of `Y`, gives `c` and a neighbourhood `V` of `0` with `c · dg (e '' K) = dX K` for the
compact open `K ⊆ V`; `AmbientExponentialProof.measure_image_eq_of_compact_open` extends this to
all open `W` in the interior of `V`. Comparing with the hypothesis on one small open `W ∋ 0` of
finite nonzero measure (`CartanExponentialProof.exists_small`) gives `c · a = 1`.

`injective_near`. The map `(v, w) ↦ e⁻¹(e v · e w)` on `𝔱 × 𝔮` has invertible strict derivative
`(v, w) ↦ v + w` at `0` (`WeylExpChart.hasStrictFDerivAt_law`), so it is injective near `0`.
If `e w' (e w)⁻¹ = h ∈ H` with `h` close to `1`, write `h = e v` with `v` small; then
`e v · e w = e 0 · e w'` and injectivity gives `w = w'`.

`dx_map_smul` is `HarmonicAnalysis.UnitConjugation.map_selfDualMeasure_pairing_of_modulus_eq_one`
(in `Langlands/HarmonicAnalysis/UnitConjugation/SelfDualPairingTransport.lean`) for the linear
automorphism `X ↦ g • X`, which preserves the pairing (`Pairing.invariant`).
`kernelDifferential_smul` is `MatrixRepresentation.tangentMatrix_conjugation`.

`exists_adRange_equiv`. `D` is `adRange x z` as a linear equivalence
(`LinearEquiv.ofInjectiveEndo`), with determinant `lieDiscriminant F z ≠ 0`. By
`map_linearEquiv_addHaar` Haar measure scales by the inverse of `distribHaarChar F (det D)`, and
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue` identifies this with
`lieDiscriminantFactor F z ^ 2`.

`eventually_lieDiscriminantFactor_eq`. In a basis of `𝔮`, `z ↦ det (adRange x z)` is
continuous, equal to the discriminant on the open set `WeylFibres.generic x`
(`WeylFibres.isOpen_generic`) and nonzero at `z₀`; the normalized absolute value is locally
constant near a nonzero value (`Unramified.eventually_residueNormalizedAbsoluteValue_eq`).

`isAddHaarMeasure_dZ_dQ`. The pairing restricted to `𝔱` or to `𝔮` is symmetric and
nondegenerate (`WeylSplit.isSymm_restrict`, `WeylSplit.nondegenerate_restrict`), since `𝔱` and
`𝔮` are complementary (`WeylCartanFacts.isCompl_cartan_range`) and orthogonal
(`WeylCartanFacts.form_cartan_bracket`); the self-dual measure of a self-dual bicharacter is a
Haar measure (`HarmonicAnalysis.isAddHaarMeasure_selfDualMeasure`).

`torus_chart`. `WeylCartanFacts.exists_toralChart` gives a chart of the torus by the Lie
exponential and a constant `a` comparing `P.dZ x` with `dh` on it; comparing with
`N.toral x hx` on a small open set of finite nonzero measure gives `a = N.b x`. The image of a
small open neighbourhood of `0` under the chart is open in `T`, which gives the last clause.

`measurable_cartanDensity`. The density is the piecewise function equal to a function that is
locally constant on the open set `WeylFibres.generic x` (by
`eventually_lieDiscriminantFactor_eq`) and to `0` off it (`ContinuousOn.measurable_piecewise`).

`map_orbit_cartan`. Choose a closed generating matrix representation `ρ`
(`GroupScheme.Lie.exists_generating_representation`) and give `𝔤` the norm `‖X‖ = ‖dρ X‖` with
the supremum norm on matrices; its topology is the given topology of `𝔤`, since `dρ` is an
embedding. `AmbientExponentialProof.exists_chart` gives an exponential chart `e` on
`{X | ‖dρ X‖ < R}` whose values are the Lie exponentials, unique by
`CartanExponentialProof.lieExponential_unique`. Then `WeylOrbitChart.map_orbit` applies with
`Y = 𝔤`, `A` the matrices, `i = dρ`, `𝔱 = Cartan G x`, `𝔮` the range of `ad x`, `H = T`,
`B = WeylFibres.generic x`, `ρZ = cartanDensity N x` and `n = weylOrder G x`:

- `P.dx` is the image of `P.dZ x ⊗ dQ` under `(v, w) ↦ v + w`
  (`WeylCartanFacts.dx_eq_map_add`), and it is invariant (`dx_map_smul`);
- the ambient comparison `N.ambient`, rewritten through the chart, gives the hypothesis of
  `haar_chart` with `a = N.a`;
- `torus_chart`, restricted to the source of `e`, gives the torus chart with `b = N.b x`, and
  with `injective_near` the separation of cosets;
- at `z₀ ∈ B` the bracket with `z₀` is `ad z₀`, which `dρ` turns into the matrix commutator
  (`MatrixRepresentation.kernelDifferential_commutator`), and `exists_adRange_equiv` gives its
  automorphism of `𝔮` with factor `δ = |D(z₀)|⁻¹`, so that
  `ρZ z₀ · (N.a / N.b x) · δ = (N.b x / N.a) |D(z₀)| (N.a / N.b x) |D(z₀)|⁻¹ = 1`;
- `ρZ` is locally constant on `B` and vanishes off it;
- every point of `orb '' (B × T \ G(F))` has exactly `weylOrder G x` preimages in
  `B × T \ G(F)`, the generic part (`WeylFibres.card_fibre`); the full fibre in
  `𝔱 × T \ G(F)` can be larger (over `0` it is infinite as soon as `T \ G(F)` is). The quotient
  measure is s-finite (`sFinite_measures_ν`).
