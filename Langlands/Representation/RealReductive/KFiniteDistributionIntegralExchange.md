# The distributions of `R(𝔤, K)` commute with integrals of smooth families

Module `Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange`, namespace
`Langlands.RealReductive.RealReductiveGroup`. Throughout, `R : RealReductiveGroup 𝔸 G` is a
linear real reductive group, `G` carries the exponential charts `R.expChartedSpace` with model
`I = 𝓘(ℝ, R.lieAlgebra)`, `K = R.maximalCompact`, and `C_c^∞(G) = R.smoothTestFunctions`. The
module is the analytic input of the proof of `TwistedOrbitalCommutatorStatement` (module
`Langlands.Representation.RealReductive.TwistedOrbitalCommutator`): the elements of
`R.kFiniteDistributionAlgebra` may be moved across an integral over a parameter.

## Definitions

- `testApply T f`, for `T : Module.End ℂ R.smoothTestFunctions` and `f : G → ℂ`: the function
  `T f` when `f ∈ C_c^∞(G)`, and `0` otherwise. `distributionPairing_eq_testApply`:
  `distributionPairing T f = testApply T f 1`.
- `IsProductTest Φ`, for `Φ : G × G → ℂ`: `Φ` is smooth for the product model `I.prod I`
  (`ContMDiff`, order `∞`) and has compact support. These are the test functions of `G × G`.
- `IsIntegralExchange μ T`, for a measure `μ` on `G` and `T` as above, is the conjunction of
  three properties:
  - `tsupport_subset`: `tsupport (T f) ⊆ tsupport f * K` for every `f ∈ C_c^∞(G)`;
  - `isProductTest`: if `IsProductTest Φ` then `(x, y) ↦ testApply T (Φ(x, ·)) y` is again a
    product test function;
  - `integral_eq`: if `IsProductTest Φ` then for every `y`,
    `∫ testApply T (Φ(x, ·)) y dμ(x) = testApply T (y' ↦ ∫ Φ(x, y') dμ(x)) y`.

These are internal notions of the Library, introduced for the proof: the first says that `T` is
right convolution by a distribution supported on `K`, the other two that it commutes with
integration of smooth compactly supported families, which is how a distribution with compact
support acts on a parameter integral of test functions.

## Results

General lemmas, for a Lie group `M` with model `J`:
`groupDirectionalValue_eq_zero_of_notMem_tsupport` (the invariant derivative of `f` vanishes
off `tsupport f`) and `tsupport_groupDirectionalValue_subset`.

Product test functions (namespace `IsProductTest`): `continuous`, `hasCompactSupport_snd`,
`hasCompactSupport_fst`, `slice_mem` (the slices `y ↦ Φ(x, y)` are test functions),
`directional` (the invariant derivative of `Φ` in the direction `(0, X)` is a product test
function), `add`, `smul`, `comp_snd` (composition with a smooth homeomorphism in the second
variable), `exists_bound`. For a Borel measure `μ` on `G` finite on compact sets:
`integrable_fst`; `exists_dominating` (`‖Φ(x, y)‖ ≤ bound x` with `bound` the indicator of the
compact set `Prod.fst '' tsupport Φ` times a bound of `Φ`, integrable);
`contMDiff_integral_and_directional` (for every product test function `Φ`,
`y ↦ ∫ Φ(x, y) dμ(x)` is smooth, and its invariant derivative in the direction `X` is
`y ↦ ∫ D_{(0, X)} Φ(x, y) dμ(x)`); `hasCompactSupport_integral`; `integral_mem`
(`y ↦ ∫ Φ(x, y) dμ(x)` is a test function).

Values of `testApply` on test functions: `testApply_of_mem`, `testApply_mem`, `testApply_add`,
`testApply_smul`, `testApply_zero`, `testApply_one`, `testApply_mul`
(`testApply (S * T) f = testApply S (testApply T f)`), `testApply_sub`, `testApply_transport`
(`testApply (σ.transport T) f y = testApply T (f ∘ σ) (σ⁻¹ y)`), `envelopingTestAction_ι`
(`R.envelopingTestAction (ι Z)` is the right regular action of `ι (R.complexChartLieHom Z)`),
`testApply_envelopingTestAction_ι_tmul` (`ι (c ⊗ X)` acts by `c` times the invariant
derivative in the direction `R.expChartLieEquiv X`), `testApply_densityOperator`
(`densityOperator h` acts by `f ↦ (x ↦ ∫_K h(k) f(x k) dk)` when `h` is continuous on `K`).

Integral exchange (namespace `IsIntegralExchange`), for a Borel measure `μ` on `G` finite on
compact sets: `one`, `zero`, `add`, `smul`, `mul`, `transport σ`,
`envelopingTestAction_ι_tmul`, `envelopingTestAction u` (every `u ∈ U(𝔤_ℂ)`),
`densityOperator` (for `h` continuous on `K`), and `of_mem_kFiniteDistributionAlgebra`: every
`T ∈ R.kFiniteDistributionAlgebra` satisfies `IsIntegralExchange μ T`.

## Proofs

`groupDirectionalValue_eq_zero_of_notMem_tsupport`: off `tsupport f`, `h ↦ f (g h)` vanishes
near `1`, so its manifold derivative is that of a constant.

`contMDiff_integral_and_directional` applies `contMDiff_integral_of_dominated_invariantDerivatives`
(module `Langlands.Geometry.Manifold.SmoothGroupParametricIntegral`) to the family indexed by the
product test functions, `f Φ x y = Φ(x, y)`, with `step X Φ = D_{(0, X)} Φ`: the identity
`D_X (y ↦ Φ(x, y)) = (y ↦ D_{(0, X)} Φ(x, y))` is `groupDirectionalValue_prod_snd`, measurability
comes from continuity, and the domination from `exists_dominating` with `U` the whole group.

`IsIntegralExchange`:

- `one`, `zero`: direct; `tsupport f ⊆ tsupport f * K` as `1 ∈ K`.
- `add`, `smul`: the supports by `tsupport_add` and `Function.support_const_smul_subset`; the
  integrals by `integral_add` and `integral_smul`, the integrability coming from
  `integrable_fst` for the product test functions given by `isProductTest`.
- `mul`: `tsupport (S (T f)) ⊆ tsupport f * K * K = tsupport f * K`; the product test function
  of `S * T` is that of `S` applied to that of `T`, and the integral is exchanged first for `S`,
  then, pointwise in the second variable, for `T`.
- `transport σ`: `σ.transport T` sends `f` to `(T (f ∘ σ)) ∘ σ⁻¹`; the support property uses
  `σ(K) = K` (`map_maximalCompact`), and the other two apply those of `T` to
  `(x, y) ↦ Φ(x, σ y)` and compose with `σ⁻¹` in the second variable (`comp_snd`).
- `envelopingTestAction_ι_tmul`: by `testApply_envelopingTestAction_ι_tmul` the operator is
  `c • D_X`; `D_X` does not enlarge supports, `directional` and `groupDirectionalValue_prod_snd`
  give the product test function, and the second part of `contMDiff_integral_and_directional`
  gives the exchange.
- `envelopingTestAction u`: `Algebra.adjoin_induction` on `U(𝔤_ℂ)`, generated by `ι` of the
  complexified Lie algebra (`Langlands.Algebra.LieCasimir.enveloping_adjoin_range`), the
  generators by `TensorProduct.inductionOn` and `envelopingTestAction_ι_tmul`, the scalars by
  `one.smul`, sums and products by `add` and `mul`.
- `densityOperator`: if `x ∉ tsupport f * K` (closed, by `IsClosed.mul_right_of_isCompact`), then
  `f(x k) = 0` for all `k ∈ K`, so the value at `x` is `0`. The function
  `(x, y) ↦ ∫_K h(k) Φ(x, y k) dk` is smooth by `contMDiff_boundarylessWeightedIntegral` (module
  `Langlands.Analysis.BoundarylessManifoldWeightedIntegral`, applied on `G × G` with the
  integrand `((x, y), g) ↦ Φ(x, y g)` and the weight `h` on `K`), and its support lies in the
  image of the compact set `tsupport Φ × K` under `((x, y), k) ↦ (x, y k⁻¹)`. The exchange is
  Fubini (`integral_integral_swap`) for `(x, k) ↦ h(k) Φ(x, y k)`, continuous with compact
  support in `G × K`, hence integrable for `μ × dk` (`μ` is σ-finite as `G` is σ-compact).
- `of_mem_kFiniteDistributionAlgebra`: `NonUnitalAlgebra.adjoin_induction` on the generators
  `σ.transport (R.envelopingTestAction u * R.densityOperator h)` of
  `R.kFiniteDistributionAlgebra`, with `h` continuous on `K` by `IsKFiniteDensity`, and `zero`,
  `add`, `mul`, `smul`.

## Sources

No printed source is followed. The notions are internal to the Library; the arguments are
differentiation under the integral sign, Fubini's theorem, and the structure of
`R.kFiniteDistributionAlgebra` as generated by `σ_*(u * h dk)` (its definition in
`Langlands.Representation.RealReductive.KFiniteDistributionAlgebra`).
