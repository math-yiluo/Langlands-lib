# Functions of uniform moderate growth on covers of `GL_r(𝔸)` as matrix-group functions

The module `Langlands.Covering.KazhdanPatterson.KPCoverUniformGrowthForms` compares two languages
for functions on a group `E` over `GL_r(𝔸_K)`. The Fréchet spaces
`Langlands.Covering.CentralCover.UniformGrowthFrechetSpace` are defined over the adelic points of
a group scheme, with plot-smooth archimedean slices and the enveloping algebra of their Lie
algebra. The smooth genuine automorphic forms of `Langlands.Covering.GenuineAutomorphic` are
defined over the matrix group `AdelicGL K r`, with the archimedean matrix group and its
enveloping algebra `ArchimedeanGL.EnvelopingAlgebra K r`. The module reads elements of the first
as functions of the second kind. It also constructs two continuous linear maps on the Fréchet
space: evaluation of an enveloping derivative at a point (`envelopingDerivativeCLM`), and the map
into `C(E, ℂ)` with the compact-open topology (`toContinuousMapCLM`). The Borel constant term at a
point is not constructed here: the module
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction` composes
`toContinuousMapCLM` with the Borel domain average. All declarations are in the namespace
`Langlands.KazhdanPatterson` and are proved.

## Setting

`E` is a group and `p : E →* AdelicGL K r` a homomorphism.
`linearSchemeProjection p : E →* AdelicGroupPoints K (kpLinearScheme K r)` is `p` followed by the
inverse of `GeneralLinearGroupPoints.adelicEquiv K r`. For the Kazhdan–Patterson cover,
`kpCoverProjection D` is `linearSchemeProjection (kpNumberFieldAdelicProjection D)` by definition.
From the section `Frechet` on, `E` is a topological group, and the Fréchet space
`𝔉 = UniformGrowthFrechetSpace hsmooth hcalc rho (linearSchemeProjection p) s hN hrho R L` is
built with a smooth atlas `hsmooth`, its commutator datum `hcalc`, a closed matrix embedding
`rho` of positive size `N`, a rational lift `s`, an exponent `R` and a subgroup `L`. `toF f` is
the function on `E` underlying `f : 𝔉`.

## Results

- `adelicHomeomorph_linearSchemeProjection`: `adelicHomeomorph` takes
  `linearSchemeProjection p y` back to `p y`.
- `isArchimedeanSlice_linearSchemeProjection_iff`: an archimedean slice in the sense of
  `CentralCover.IsArchimedeanSlice` for `linearSchemeProjection p` is the same as an archimedean
  slice in the sense of `GenuineAutomorphic.IsArchimedeanSlice` for `p`, after transporting the
  slice along `GeneralLinearGroupPoints.infiniteHomeomorph`.
- `continuous_toFun`, `isLeftInvariantUnder_toFun`, `isRightInvariantUnder_toFun`: the function
  `toF f` is continuous, left invariant under the range of `s` and right invariant under `L`.
  These are fields of the defining submodule.
- `isArchimedeanSlice_sliceFamily`, `isArchimedeanSmooth_toFun`: the slice of `f` chosen at `e`,
  carried to the archimedean matrix group by `plotSmoothGeneralLinearEquiv`, is an archimedean
  slice for `p`; so `toF f` is archimedean-smooth for `p`.
- `hasFiniteLevel_toFun`: if `L` has finite level for `linearSchemeProjection p`, then `toF f` has
  finite level for `p`. The witness of `IsFiniteLevelSubgroup` is a neighbourhood `V` of the
  identity of `E` whose points with trivial archimedean component (in the scheme points) lie in
  `L`, that is, a relative neighbourhood of the identity in the preimage of the finite adelic
  subgroup. For `y ∈ V` with `AdelicGL.infinite K r (p y) = 1`, the archimedean component of
  `linearSchemeProjection p y` is trivial (`infiniteHomeomorph_infinite` and
  `adelicHomeomorph_linearSchemeProjection`), so `y ∈ L` and `toF f` is right invariant by `y`.
- `envelopingDerivative_toFun`: for an open map `p`, the enveloping derivative
  `GenuineAutomorphic.envelopingDerivative p a (toF f) e` is the value at `1` of the slice of `f` at
  `e` acted on by the element of the scheme enveloping algebra that corresponds to `a` under
  `GeneralLinearGroupPoints.infiniteEnvelopingEquiv`. The proof computes the derivative on a slice
  (`envelopingDerivative_eq_of_slice`) and uses that `plotSmoothGeneralLinearEquiv` intertwines the
  two enveloping actions (`plotSmoothGeneralLinearEquiv_envelopingAction`).
- `hasUniformModerateGrowth_toFun`: if the `R`-th power of the adelic norm of `rho` is bounded by
  `C · height^k` of the adelic matrix height, then `toF f` has uniform moderate growth for `p`.
  The bound on each derivative from the definition of the space is combined with this
  comparison.
- `envelopingDerivativeCLM`, `envelopingDerivativeCLM_apply`: for a covering map
  `linearSchemeProjection p`, the enveloping derivative by `a` at `e` is the continuous linear
  form `‖π e‖^R` times the evaluation at `e` of the bounded weighted derivative
  (`weightedDerivativeCLM`); for an open map `p` its value at `f` is
  `envelopingDerivative p a (toF f) e`.
- `toContinuousMapCLM`, `toContinuousMapCLM_apply`: for continuous `p`, `f ↦ toF f` is a
  continuous linear map into `C(E, ℂ)` with the compact-open topology. On a compact set the weight
  `‖π e‖^R` is bounded (the adelic norm of `rho` is a constant multiple of the continuous adelic
  height `RepresentationGrowth.adelicHeight`), and `toF f` is the weight times the weighted
  derivative by `1`, which depends continuously on `f` in the supremum norm. This gives uniform
  convergence on compact sets.
- `exists_kpMatrixEmbedding K r`: `GL_r` over `K` has a closed matrix embedding `rho` of positive
  size such that for every `R` the `R`-th power of its adelic norm is at most `C · height^k` of
  the adelic matrix height, for some `C ≥ 0` and `k : ℕ`. For `r > 0` this is the standard
  representation, whose adelic norm is a constant multiple of the height
  (`adelicSourceNorm_standard`, `height_eq_scalar_mul_sourceNorm`); the height is at least `1`,
  so the power `R` is at most the natural power `⌈max R 0⌉`. For `r = 0` the adelic group is
  trivial, and the closed embedding of positive size given by
  `exists_positiveMatrixEmbedding_of_isClosedSubgroup` works with `k = 0`.
