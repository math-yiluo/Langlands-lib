# The induced image of the reversal inside segments

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImage`, namespace
`Langlands.NormalizedIntertwining.Archimedean.Stages`. Notation as in `SegmentStageFamily.md`
and `SegmentHolomorphy.md`; `C₀ = segmentBlockShape n k`, `w = segmentReversal k`,
`λ(t) = segParam ψ t`.

Let `J_i` be blocks of the segment block shape. Let
`T_i : (J_i)_K → I(w_i π_i^{k_i+1}, w_i ψ_i)_K` be maps of `(𝔤, K)`-modules into the induction
of the reversed copies of `π_i` at the reversed base vector (`hT`). This module builds the
induced maps `E(t) : I(J, t) → I(wπ, wλ(t))`. It shows that they are maps of
`(𝔤, K)`-modules, injective when the `T_i` are, and given by one `t`-independent map on the
compact charts. Their image is the image of the value at `λ(t)` of the centred family of
segment presentations when `range T_i = range A_i` for the values `A_i` at `ψ_i`.

## Maps of `K`-finite functions

For spaces `V₁`, `V₂` of smooth functions stable under `K` and right derivatives, a map of
`(𝔤, K)`-modules between their `K`-finite functions (`kFiniteRep`, `kFiniteLie`) commutes on
functions with right translation by `K` (`kFiniteMap_rightTranslation`) and with right
derivatives (`kFiniteMap_rightDerivative`). `kFiniteMapExtend` extends it linearly to all
functions, with `kFiniteMapExtend_apply`, `kFiniteMapExtend_mem`,
`kFiniteMapExtend_rightTranslation` and `kFiniteMapExtend_rightDerivative`. This applies to the
`K`-finite functions of a block (`Block.gkRep`, `Block.gkLie`) and of an induced space.

## Transport and generalities

- `inducedKFinite_congr`: equal shapes, with heterogeneously equal blocks and parameters, have
  equal spaces of `K`-finite induced functions. `castChart` identifies the compact charts of
  equal shapes, and `castChart_slice` transports compact restrictions.
- `smooth_of_mem_inducedSpace`, `unipotent_of_mem_inducedSpace`: functions of `I(π, s)` are
  smooth and left invariant under the unipotent radical.
- `segRevParam_segParam`: the parameter of the reversed refinement at `λ(t)`, relative to the
  twist `t`, is `permutedParameter Fin.revPerm ψ_i` on segment `i`.

## The embedding `E(t)`

- `segTE T i = kFiniteMapExtend (T i)`, with `segTE_apply`, `segTE_mem`,
  `segTE_rightTranslation` and `segTE_rightDerivative`.
- `segE_mem`: `stageMap C₀ t (⊗_i segTE T i)` sends the `K`-finite functions of `I(J, t)` into
  those of `I(wπ, wλ(t))` on `permutedShape (segmentShape n k) w`. This is
  `stageMap_coarse_mem_inducedKFinite` into the induction along the reversed refinement,
  transported by `flatten_segRef'`. `slice_mem_prodSpan_kFinite`: the slices of `h ∈ I(J, t)_K`
  at unitary points lie in the span of products of the `(J_i)_K`.
- `segEMap T hT t` is the restricted linear map, `segE_isGK'` and `segE_isGK` show that it is
  a map of `(𝔤, K)`-modules (`LeviTensor.restrict_mem_coefficientIntertwiners`, with
  `stageMap_mul_compact` and `stageMap_rightDerivative_of_kFinite`), and `segE T hT t` is the
  resulting `InducedMap`. `segE_apply`: on functions it is `stageMap C₀ t (⊗_i segTE T i)`.
- `segE_injective`: if every `T_i` is injective, so is `E(t)`. The maps `segTE T i` are
  injective on `(J_i)_K`, so their tensor product has a left inverse on the span of products
  (`exists_tensorMap_leftInverse`). Then `eq_zero_of_stageMap_eq_zero` applies.
- `segEChart T` is the chart map: for a compact chart `φ` of `C₀`,
  `segEChart T φ κ x = (∏_i χ_i(x_i))⁻¹ · (⊗_i segTE T i)(φ κ)(coarseLevi x)`. Here `χ_i` is
  the inducing character of `segRef' n k i` at `permutedParameter Fin.revPerm ψ_i`.
  It does not depend on `t`. `segEChart'` is it transported to the permuted segment shape
  (`castChart`).
- `segE_compactRestriction`: `compactRestriction (E(t) h) = segEChart' T (compactRestriction h)`
  for every `t`. The flattened slice of an induced map (`slice_flatten_stageMap`) has the
  inducing characters at the parameters of `segRevParam_segParam`, independent of `t`.

## The image

Let `P_i` be families for the reversals of the segments, regular at `ψ_i`, and let `T_i` be
injective with `range T_i = range A_i`, `A_i = (P i).value ψ_i`.

- `segParam_sub`: along `λ(t)` the parameter of segment `i` relative to `t` is `ψ_i`.
- `segTE_injOn`: `segTE T i` is injective on `(J_i)_K`.
- `segS` is the composite of `A_i`, with values in `range T_i`, and the inverse of `T_i` onto its
  range (`LinearEquiv.ofInjective`): `T_i ∘ segS_i = A_i` (`segS_spec`). `segSE` extends it to
  all functions. It maps into `(J_i)_K` (`segSE_mem`) with `segTE ∘ segSE = inducedMapExtend A_i`
  there (`segTE_segSE`). It commutes with right translation by `K_i` and with right
  derivatives (`segSE_rightTranslation`, `segSE_rightDerivative`), since `T_i` does and is
  injective.
- `segE_range`: `range E(t) = range ((segCentredFamily P hreg).value (λ(t)))`.
  - (⊆) The values of `segTE T i` lie in the images of the `A_i`. Exactness of induction in
    stages (`exists_stageMap_lift`) gives, for each `h`, an `f ∈ I(π, λ(t))_K` with
    `stageMap C₀ t (⊗ A_i) f = E(t) h`. The left side is the value of the centred family
    (`segCentredFamily_value_apply`).
  - (⊇) For `f ∈ I(π, λ(t))_K`, `h = stageMap C₀ t (⊗_i segSE_i) f` lies in `I(J, t)_K`
    (`stageMap_mem_inducedKFinite_coarse`). Then `E(t) h = stageMap C₀ t (⊗_i A_i) f`
    (`stageMap_comp`, `StageTensor.tensorMap_comp`, `stageMap_congr`).

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640: `I(J, t)` is realized inside
`I(wπ, wλ(t))` as the image of the operator of the reversal inside segments, by induction in
stages from the realizations of the `J_i` and exactness of induction.
