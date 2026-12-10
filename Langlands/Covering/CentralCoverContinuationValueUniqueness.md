# Uniqueness of the values of continuations on a covering

A continuation in the sense of `IsCoverMeromorphicContinuationOn` of
`Langlands.Covering.CentralCoverSmoothEisensteinStatements` is a family
`c : X → E → ℂ` on a finite-dimensional complex parameter space `X`, with a
domain of holomorphy `D`, such that `λ ↦ c λ g` is meromorphic in linear
coordinates with domain `D` for every point `g` of the covering `E`
(`IsMeromorphicInCoordinatesOn` of
`Langlands.Analysis.Meromorphic.LinearCoordinates`), and `c λ` equals the
original operation at `λ` whenever `regular R₀ λ` holds for some threshold
`R₀`. This module proves that two continuations of the same operation have
the same value at every parameter in both domains of holomorphy, so that the
value of a continuation does not depend on the choice of the continuation.

## Results

- `eqOn_of_isMeromorphicOn_of_eqOn_isOpen`: two scalar meromorphic functions
  `f₁`, `f₂` on `ℂⁿ`, with domains of holomorphy `D₁` and `D₂`, that agree on
  `O ∩ D₁ ∩ D₂` for a nonempty open set `O` agree on all of `D₁ ∩ D₂`. The
  local data of meromorphy give local denominators on all of `ℂⁿ`
  (`HasLocalDenominators`), and the identity theorem for functions with local
  denominators, `eq_of_hasLocalDenominators` of
  `Langlands.Analysis.Meromorphic.ContinuationUniqueness`, applied on the
  connected set `ℂⁿ`, propagates the agreement near a point of `O`.
- `IsCoverMeromorphicContinuationOn.eq_of_mem`: let the regular regions
  `{λ | regular R λ}` decrease as `R` grows and be open and nonempty in every
  linear coordinate system. If `c₁` with domain `D₁` and `c₂` with domain `D₂`
  are continuations of the same operation, then `c₁ λ = c₂ λ` for `λ ∈ D₁ ∩ D₂`.
  Fix a point `g` of the covering and coordinates `e : ℂⁿ ≃ X` from a basis.
  On the open nonempty set of parameters regular for `max R₁ R₂`, where `R₁` and
  `R₂` are the thresholds of the two continuations, both continuations equal the
  original operation, so the previous result applies to `λ ↦ c₁ λ g` and
  `λ ↦ c₂ λ g` in these coordinates.
- `IsCoverMeromorphicContinuationOn.eq_of_mem_regularParameter`: the same for
  the regular parameters `r.IsRegularParameter hA hT` of a parabolic root
  presentation `r` with split tori. These regions decrease with the threshold
  (each is defined by strict lower bounds on real parts), and they are open and
  nonempty in coordinates by `isOpen_regularParameter_inCoordinates` and
  `nonempty_regularParameter_inCoordinates` of
  `Langlands.Global.AdelicEisensteinRegularRegion`.
