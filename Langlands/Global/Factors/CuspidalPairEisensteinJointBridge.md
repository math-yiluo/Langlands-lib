# Bridges between adelic slices and joint archimedean coefficients

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointBridge`.

## Purpose

A section `φ` of the cuspidal-pair Eisenstein series (`IsSection T T' φ`) has two descriptions of
its Levi slices that this module connects.

- **Finite slices.** The module `CuspidalPairEisensteinPadicSemilocalSlice` represents the slice
  `M ↦ twisted φ s (leviEmbedding M * g)` on the full adelic Levi by a tensor
  `z ∈ ⨂_{b ∈ Fin 2} pairCarrier C₀.Space C₁.Space b` of two finite realizations: the predicate
  `RepresentsSlice C₀ C₁ φ s g z` says
  `twisted φ s (leviEmbedding M * g) = levFactor s M * finiteSliceEvaluation C₀ C₁ z M` for all `M`.
- **Joint archimedean coefficients.** The module `CuspidalPairEisensteinJointRealization` writes a
  pair of cusp forms through block models of their local components at all infinite places:
  `cuspidalJointRealization e₀ e₁` sends a joint coefficient in
  `JointCoefficients (PairFinite T₀ T₁) π = (A₀ ⊗ A₁) ⊗ ⨂_i ⨂_b (π i b).KFinite` to the function
  `m ↦ φ₀(ι_∞(m_{·0})) φ₁(ι_∞(m_{·1}))` on the product of the archimedean Levi subgroups, where
  `ι_∞ = jointInclusion` places a family of archimedean components into the adelic group with
  identity finite component.

The main result, `finiteSliceEvaluation_jointLevi`, evaluates a finite slice at a Levi point whose
archimedean part is a joint archimedean Levi element `m` and whose finite part is a finite Levi
element `e`, and expresses the value as the joint realization at `m` of an explicit joint
coefficient: the finite Levi element acts only on the finite parts `A₀ ⊗ A₁`. This is the
compact-picture description of induced sections with values in cusp forms on the Levi of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §II.1,
pp. 643–644, and the scalar evaluation at the identity of the Levi of the Appendix, p. 668, written
at all infinite places at once; the cusp-form decomposition used is the Library's
`allPlaceTensorEquiv` (module `CuspidalPlaceTensorDecomposition`), the analogue of the restricted
tensor product decomposition of the Appendix, p. 671. The constructions are derived: the paper
uses these identifications without writing them out.

The module also contains the finite-dimensionality and support facts for joint coefficients and
the group-theoretic facts on joint inclusions that are needed to write a section through a joint
realization.

## Compact-stable supports of joint coefficients

Namespace `Langlands.NormalizedIntertwining.Archimedean`.

- `finiteDimensional_gkRep_orbit ρ v`: for a block `ρ : Block 𝕜 n` and a compact-finite vector
  `v : ρ.KFinite`, the span of the orbit `{ρ.gkRep k v | k ∈ U(n, 𝕜)}` is finite-dimensional.
- `finiteDimensional_compactAction_orbit π v`: for blocks `π : Blocks 𝕜 B` and a Levi coefficient
  `v : LeviCoefficients π`, the span of the orbit of `v` under the compact Levi
  (`compactAction π q`, from the module `JointCompactExpansion`) is finite-dimensional. The proof
  reduces to pure tensors, whose orbit lies in the tensor product of the orbit spans of the
  factors.
- `range_lTensor_map_mono h`: if `V i ≤ V' i` for all `i`, then the range of
  `lTensor W (⨂_i (V i).subtype)` is contained in that of `lTensor W (⨂_i (V' i).subtype)`.
- `rTensor_mem_range_lTensor f g hx`: an operator `f` on the first factor `W` preserves the range
  of `lTensor W g` (from `rTensor ∘ lTensor = map = lTensor ∘ rTensor`).
- `exists_compactStable_support s` (**compact-stable supports**): every finite set `s` of joint
  coefficients in `W ⊗ ⨂_i LeviCoefficients (π i)` lies in the range of
  `lTensor W (⨂_i (V i).subtype)` for subspaces `V i` that are finite-dimensional and stable under
  the compact Levi `compactAction (π i) q`. Every single joint coefficient has such subspaces, by
  induction on the tensor structure: for `c ⊗ ⨂_i f_i` take the orbit spans of the `f i` (above),
  for a sum the sums of the subspaces of its terms. For `s`, take for each `i` the supremum over
  the elements of `s`.

## Joint inclusions of archimedean Levi elements

Namespace `Langlands.Global.CuspidalPairEisenstein`. The infinite places are indexed by
`InfinitePlaceFamily.Index F`, with local field `placeField i` and place model `placeModel i`.

- `indexFamily_induction P h1 hstep x`: a property of families `x : ∀ i : Index F, G i` (monoids)
  that holds for the identity family and survives changing one identity entry holds for every
  family. Proof by induction over the finite set of places where the family is already
  reproduced.
- `jointLeviInclusion : JointLevi placeField (blockShape r t) →* FullLevi F (blockShape r t)`,
  `m ↦ (b ↦ jointInclusion (size b) (i ↦ m i b))`: the adelic Levi element with archimedean Levi
  entries `m i` at the infinite places and identity finite component.
- `jointLeviInclusion_update m j a hm`: if `m j = 1`, then
  `jointLeviInclusion (update m j a) = placeLevi (placeModel j) a * jointLeviInclusion m`, where
  `placeLevi` is the one-place Levi inclusion of the module `CuspidalPairEisensteinArchimedeanSection`.
- `jointInclusion_mem K H hH x hx`: if the place inclusions send subgroups `H i` into a subgroup
  `K` of the adelic group, then `jointInclusion n x ∈ K` whenever `x i ∈ H i` for all `i`.
  Special cases: `jointInclusion_mem_unipotent` (unipotent radicals of the block parabolic) and
  `jointInclusion_mem_standardCompact` (a family of orthogonal or unitary matrices goes into the
  standard maximal compact subgroup `PrimitiveAdelicHeight.standardCompact F n`).
- `jointInclusion_leviEmbedding m`: `jointInclusion` of the family of embedded Levi elements is the
  embedding of `jointLeviInclusion m`.
- `levFactor_jointLeviInclusion s m`: the Levi factor `levFactor s` of `jointLeviInclusion m` is the
  product over the infinite places of the inducing characters
  `inducingCharacter (blockShape r t) (placeParameter r t s) (m i)`.
- `commute_of_finite_infinite hx hg`: an adelic element with identity finite component commutes
  with one with identity infinite component.
- `exists_parabolic_factor_finite p hk hh`: if `p k` (with `k` in the standard compact subgroup)
  has identity infinite component, there are `q` and `k'` with `q k' = p k`, `k'` in the standard
  compact subgroup, `q` with identity infinite component, `k'` with identity infinite component and
  the same finite component as `k`, and Levi part of `q` equal to `leviPair 1 e` with `e` the finite
  Levi part of `p`. (Take `q = pair 1 (finite p)` and `k' = ofInfinite (infinite p) * k`.)

## Tensors of a pair of cusp forms as joint coefficients

For cuspidal realizations `T₀` of `GL(r+1)` and `T₁` of `GL(t+1)` and block models
`e₀ i : (π i 0).KFinite ≃ₗ T₀.placeDensityModels.subspace i`,
`e₁ i : (π i 1).KFinite ≃ₗ T₁.placeDensityModels.subspace i`:

- `blockTensorEquiv_finite T e d y`: the block tensor decomposition
  `blockTensorEquiv T e : A ⊗ ⨂_i (ρ i).KFinite ≃ₗ T.Space` turns the finite adelic action on the
  finite part `A` (`rTensor` of `A.toRepresentation d`) into `T.realization.finiteRepresentation d`
  (from `fullTensorEquiv_finite`).
- `pairRegroup_rTensor T₀ T₁ f₀ f₁ Y`: the regrouping `pairRegroup T₀ T₁` of joint coefficients
  into one factor per cusp form carries `rTensor (map f₀ f₁)` to `map (rTensor f₀) (rTensor f₁)`.
- `pairDecomposition e₀ e₁ : T₀.Space ⊗ T₁.Space ≃ₗ JointCoefficients (PairFinite T₀ T₁) π`, the
  inverse block decompositions of the two factors followed by the inverse regrouping.
- `cuspidalJointRealization_pairDecomposition e₀ e₁ v₀ v₁ m`: the joint realization of the joint
  coefficient of `v₀ ⊗ v₁` at `m` is
  `realizationEval T₀.realization (jointInclusion (r+1) (i ↦ m i 0)) v₀ *
  realizationEval T₁.realization (jointInclusion (t+1) (i ↦ m i 1)) v₁`, the product of the two
  cusp forms at the joint inclusions of the two Levi entries.
- `pairDecomposition_finite e₀ e₁ d₀ d₁ X`: the joint coefficient of
  `map (finiteRepresentation d₀) (finiteRepresentation d₁) X` is obtained from that of `X` by
  `rTensor (map (A₀.toRepresentation d₀) (A₁.toRepresentation d₁))`: the finite actions move to
  the finite parts.

## Finite slices as vectors of the cusp forms

For finite slices `A₀ : S₀.FiniteSlice`, `A₁ : S₁.FiniteSlice` of cuspidal realizations (finite
realizations `A.subspace` contained in the realization `S.realization`):

- `smooth_left_offset hφ P x`: for a section `φ` and an archimedean place model `P`, the function
  `y ↦ φ (x * P.inclusion y)` is smooth on the matrix group at that place.
- `sliceLift A : A.subspace.Space →ₗ S.Space`, the vectors of the finite slice as vectors of the
  realization; `toContinuous_sliceLift` (same continuous function) and `sliceLift_representation`
  (intertwines the finite adelic actions).
- `tprod_eq_pairTensor f`: a pure tensor over `Fin 2` is the pair tensor `pairTensor (f 0) (f 1)`;
  `pairTensor_linearMap_ext`: two linear maps out of `⨂_b pairCarrier V₀ V₁ b` agreeing on pair
  tensors are equal.
- `sliceTensorLift A₀ A₁ : ⨂_b pairCarrier A₀.subspace.Space A₁.subspace.Space b →ₗ S₀.Space ⊗ S₁.Space`,
  with `sliceTensorLift_pairTensor`: `pairTensor f₀ f₁ ↦ sliceLift A₀ f₀ ⊗ sliceLift A₁ f₁`.
- `sliceTranslate C₀ C₁ e`, the action of a finite Levi element `e` on pair tensors
  (`sliceTranslate_pairTensor`: `pairTensor f₀ f₁ ↦ pairTensor (C₀.representation (e 0) f₀)
  (C₁.representation (e 1) f₁)`), with
  - `finiteSliceEvaluation_sliceTranslate`: `finiteSliceEvaluation (sliceTranslate e z) M =
    finiteSliceEvaluation z (M * leviPair 1 e)`;
  - `sliceTensorLift_sliceTranslate`: `sliceTensorLift (sliceTranslate e z) =
    map (finiteRepresentation (e 0)) (finiteRepresentation (e 1)) (sliceTensorLift z)`.
- `finiteSliceEvaluation_jointLeviInclusion e₀ e₁ A₀ A₁ z m`:
  `finiteSliceEvaluation A₀.subspace A₁.subspace z (jointLeviInclusion m) =
  cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z)) m`.
- **`finiteSliceEvaluation_jointLevi e₀ e₁ A₀ A₁ e z m`**:
  `finiteSliceEvaluation A₀.subspace A₁.subspace z (jointLeviInclusion m * leviPair 1 e) =
  cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
  (map (S₀.realization.finiteRepresentation (e 0)) (S₁.realization.finiteRepresentation (e 1))
  (sliceTensorLift A₀ A₁ z))) m`.
  Proof: move `e` into the tensor by `finiteSliceEvaluation_sliceTranslate` and out of the lift by
  `sliceTensorLift_sliceTranslate`, then compare both sides on pair tensors, where they are the
  product of the two cusp forms at the joint inclusions (`finiteSliceEvaluation_pairTensor`,
  `toContinuous_sliceLift`, `cuspidalJointRealization_pairDecomposition`).
- `representsSlice_parabolic hφ hz p e hp`: if `z` represents the slice of `φ` at `g` and `p` is a
  parabolic element whose Levi part is `leviPair 1 e`, then
  `levFactor s (leviPair 1 e) • sliceTranslate C₀ C₁ e z` represents the slice at `p g` (from the
  left-parabolic law `twisted_parabolic_offset` of the module
  `CuspidalPairEisensteinArchimedeanSection`).

## Implementation notes

- The lemmas `placeLevi`, `inclusion_leviEmbedding`, `inclusion_mem_unipotent`,
  `inducingCharacter_place` and `twisted_parabolic_offset` are private in
  `CuspidalPairEisensteinArchimedeanSection` and are used through `open private`.
- The spaces of the realizations carry `AddCommGroup` instances that the Library declares
  privately (in `CuspidalPairEisensteinPadicLocalSlice`) or locally (in
  `CuspidalPairEisensteinJointRealization`). Each of the two last sections activates the instances
  of the module whose statements it uses, so that its tensor products are the same types as there;
  the proofs compare linear maps on generators (`TensorProduct.ext'`, `pairTensor_linearMap_ext`)
  and use term-mode equalities rather than rewriting under these instances.
