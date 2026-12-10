# Compact averages of continued Eisenstein series on a finite central covering

Let `π : E → G(𝔸)` be a finite central covering, `P` a parabolic subgroup with
Iwasawa compact subgroup `K`, and `φ` a continuous section on `E`, left
invariant under the covering parabolic subgroup and of moderate growth. For a
compact subgroup `B ⊆ E` with `π(B) ⊆ K`, a finite measure `ν` and a continuous
weight `w`, write

\[
A_w\varphi(x)=\int_B w(k)\,\varphi(xk)\,d\nu(k)
\]

(`coverRightCompactKernelAverage`). A meromorphic continuation of an operation
(`IsCoverMeromorphicContinuationOn` of
`Langlands.Covering.CentralCoverSmoothEisensteinStatements`) is a family
`c(λ)` whose value at each point of `E` is meromorphic in linear coordinates
with domain of holomorphy `D`, and which agrees with the operation for
sufficiently regular `λ`.

The main result: if `c₁` continues the Eisenstein series of `φ` and is locally
a meromorphic family in spaces of uniform moderate growth of finite level, and
`c₂` continues the Eisenstein series of `A_w φ`, then
`A_w (c₁ λ) = c₂ λ` wherever both are holomorphic. Thus averaging commutes with
meromorphic continuation, as it does with summation of the series in the region
of convergence (`exists_regular_compactAverage_eisensteinSeries` of
`Langlands.Covering.CentralCoverEisensteinCompactAverage`).

## Scalar meromorphic functions

`HasLocalDenominators f D Ω` (`Langlands.Analysis.Meromorphic.ContinuationUniqueness`)
says that near every point of `Ω`, `f` is a quotient `a / q` of holomorphic
functions on a connected open set, `q` not identically zero, holding on `D`.

- `hasLocalDenominators_univ_of_isMeromorphicOn`: a scalar meromorphic
  function on `ℂⁿ` has local denominators at every point (the local
  presentation is part of `IsMeromorphicOn`).
- `isMeromorphicOn_of_hasLocalDenominators`: conversely, holomorphy on an open
  dense `D` and local denominators everywhere give `IsMeromorphicOn` with
  domain of holomorphy `D`.
- `IsCoverMeromorphicContinuationOn.observation_eq_of_mem`: let `c₁`, `c₂`
  continue two operations, with a regularity predicate whose regions are open,
  nonempty and decreasing in the threshold, and let `obsv` be a scalar
  observation of functions on `E` such that `λ ↦ obsv(c₁ λ)` has local
  denominators and is holomorphic on `D₁` in every coordinate system. If
  `obsv` carries the first operation at `λ` to the value at `y` of the second
  for all sufficiently regular `λ`, then `obsv(c₁ λ) = c₂(λ)(y)` for all
  `λ ∈ D₁ ∩ D₂`. Proof: in coordinates both sides have local denominators and
  agree on a nonempty open regular region, so they agree on the intersection
  of their domains of holomorphy by uniqueness of continuation
  (`eq_of_hasLocalDenominators` of
  `Langlands.Analysis.Meromorphic.ContinuationUniqueness`).

## Germs in spaces of uniform moderate growth

In this section a family `c : X → (E → ℂ)` has local germs if, in a linear
coordinate system `e`, around every point there are an open set `W`, a growth
exponent `R`, a finite-level subgroup `L` and a meromorphic family
`f : W → UniformGrowthFrechetSpace … R L` with domain of holomorphy
`e⁻¹ D ∩ W` whose underlying functions are `c(e s)` on that domain.

- `hasLocalDenominators_observation_of_frechetGerms`: if an observation `obsv`
  is a continuous linear form on each space `UniformGrowthFrechetSpace … R L`,
  then `s ↦ obsv(c(e s))` has local denominators at every point and is
  holomorphic on the open set `e⁻¹ D`. Proof: the observation of a meromorphic
  germ is a scalar meromorphic germ with the same denominators
  (`Langlands.Analysis.IsMeromorphicOn.hasLocalDenominators_of_eqOn` of
  `Langlands.Analysis.WeakHolomorphicRemovableSingularity`); the local
  statements glue (`Langlands.Analysis.hasLocalDenominators_univ_of_forall_opens`,
  same module).
- `isOpen_dense_preimage_of_frechetGerms`: local germs make `e⁻¹ D` open and
  dense, since each germ's domain of holomorphy is open and dense in its
  chart.
- `isMeromorphicInCoordinatesOn_of_frechetGerms`: local germs in every
  coordinate system make `λ ↦ c(λ)(g)` meromorphic in coordinates
  (`IsMeromorphicInCoordinatesOn` of
  `Langlands.Analysis.Meromorphic.LinearCoordinates`) with domain of
  holomorphy `D`, for each `g ∈ E`; the observation is evaluation at `g`,
  continuous on each space (`UniformGrowthFrechetSpace.evalCLM`).

## Compact averages

- `coverRightCompactKernelAverage_continuation_eq_of_mem`: in the situation
  described above, `A_w (c₁ λ) = c₂ λ` for all `λ ∈ D₁ ∩ D₂`.

Proof. Fix `y ∈ E` and apply `observation_eq_of_mem` with the observation
`u ↦ A_w u (y)`. It is a continuous linear form on each space of uniform
moderate growth (`exists_compactAverageCLM` of
`Langlands.Covering.CentralCoverUniformGrowthCompactObservation`), so
`hasLocalDenominators_observation_of_frechetGerms` applies to `c₁`. On a
regular region, the average of the Eisenstein series of `φ` is the Eisenstein
series of `A_w φ` (`exists_regular_compactAverage_eisensteinSeries`). The
regular regions of `ParabolicRootPresentation.IsRegularParameter` are open and
nonempty in coordinates (`isOpen_regularParameter_inCoordinates`,
`nonempty_regularParameter_inCoordinates` of
`Langlands.Global.AdelicEisensteinRegularRegion`).
