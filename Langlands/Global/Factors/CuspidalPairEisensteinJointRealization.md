# The joint realization of a pair of cusp forms at the infinite places

Let `F` be a number field and let `T₀`, `T₁` be cuspidal realizations (`CuspidalOperatorRealization`) on `GL_{r+1}` and `GL_{t+1}`. This module writes a pair of cusp forms of `T₀` and `T₁` through block models of their local components at every infinite place. It shows that evaluating the pair at archimedean points of the Levi subgroup `GL_{r+1} × GL_{t+1}` of the two-block shape `blockShape r t` is a joint Levi realization (`IsJointRealization`, from the module `JointRealization`) over all infinite places at once.

The module has three parts. Generic closure and reduction lemmas for Levi realizations and joint realizations come first (namespace `Langlands.NormalizedIntertwining.Archimedean`). Evaluation of automorphic forms at points that differ from a fixed point only at one infinite place comes next. The cusp-form joint realization comes last (namespace `Langlands.Global.CuspidalPairEisenstein`).

## Generic lemmas on Levi and joint realizations

- `isLeviRealization_zero`, `IsLeviRealization.add` and `IsLeviRealization.smul`: the zero map is a Levi realization, and Levi realizations are closed under sums and scalar multiples.
- `productRealization f` is the realization by products of block maps. Here `f b` is a linear map from the `K`-finite vectors of the block `π b` to functions on `GL_{n_b}(𝕜)`, and `productRealization f` sends `⊗_b v_b` to `m ↦ ∏_b f_b(v_b)(m_b)` (`productRealization_tprod`). By `isLeviRealization_productRealization`, it is a Levi realization when three conditions hold. The values of every `f b` are smooth. Each `f b` turns the compact action `gkRep k` into right translation by `k`. Each `f b` turns the derivative `blockDerivative X` (the Lie action of `1 ⊗ X`) into the right derivative along `X`.
- `slotRealization_zero`, `slotRealization_add`, `slotRealization_update_add` and `slotRealization_update_smul`: a slot map of a linear map `Θ` on joint coefficients is additive in the vector of `W` and linear in each fixed coefficient vector at another place.
- `isJointRealization_of_tprod`: to prove `IsJointRealization Θ`, it suffices to check the slot laws when the fixed coefficient vector at every place is a pure tensor. The proof is an induction over the finite set of places whose coefficient vector is not yet a pure tensor. It uses the multilinearity of the slot maps and the closure of Levi realizations under sums and scalar multiples.

## Points that move at one infinite place

The infinite places are indexed by `InfinitePlaceFamily.Index F`, the real places followed by the complex places.

- `placeField i` is `ℝ` at a real and `ℂ` at a complex indexed place, and `placeModel i` is the corresponding `ArchimedeanPlaceModel`.
- `jointInclusion n : (∀ i, GL_n(placeField i)) →* GL_n(𝔸_F)` assembles one component at every infinite place into an adelic element with identity finite component. `component_jointInclusion` and `finite_jointInclusion` give its components. `jointInclusion_mulSingle` says that a family with a single nontrivial entry goes to the place inclusion of that entry. `jointInclusion_update` says that the assembly after replacing the entry at `i` by `a` is the place inclusion of `a` times the assembly after resetting the entry at `i` to `1`: `jointInclusion n (update x i a) = ι_i(a) · jointInclusion n (update x i 1)`.
- `archimedeanMatrix_ext` states extensionality of archimedean matrices by their components at all real and complex places. `conjugateDirection_eq_self` says that conjugation by an element whose component at the place `i` is the identity fixes every Lie direction supported at `i`.
- `compactCast i` and `lieCast i` identify the unitary group and the complexified matrix Lie algebra over `placeField i` with the compact group `Compact n i` and the Lie algebra `Lie n i` of the place, which are the same objects after splitting the index into a real or complex place. `inclusion_toUnits` and `lieInclusion_lieCast` compare them with the place inclusions.
- `realizationEval S x` evaluates a realized automorphic form of `S` at the adelic point `x`. `placeSlot S i y` sends a vector `v` to the function `g ↦ v(ι_∞(y'))` on `GL_n(placeField i)`, where `y'` is `y` with its entry at `i` replaced by `g` and `ι_∞` is `jointInclusion n` (`placeSlot_apply`). It is a slice of the place model (`placeSlot_eq_slice`), so its values are smooth (`contMDiff_placeSlot`). The compact action of the place becomes right translation (`placeSlot_compact`). The Lie action of `1 ⊗ X` at the place becomes the right derivative along `X` (`rightDerivative_placeSlot`); conjugation does not change the direction because the base point `ι_∞(y')` with entry `1` at `i` has identity component there.

## Cusp forms through block models

The constructions of this section and the next take the instance `[CompactSpace (AdeleQuotient F)]` as an explicit argument, because the tensor decomposition `T.allPlaceTensorEquiv` that they use is stated under it. For a number field the Library supplies this instance by the theorem `compactSpace_adeleQuotient`.

- `IsBlockModel D i ρ e` says that the linear isomorphism `e` from the `K`-finite vectors of a block `ρ` at the place `i` to the chosen source subspace `D.subspace i` of an operator realization intertwines two pairs of actions. It takes `ρ.gkRep` to `D.sourceCompact i`, through `compactCast`, and `ρ.gkLie` to `D.sourceLie i`, through `lieCast`.
- `blockTensorEquiv T e` is the linear isomorphism from `A ⊗ (⨂_i (ρ i)_K)` to the cusp forms of `T`, where `A` is the finite part `T.finiteInfiniteDecomposition.finite`. It is the tensor product of the block isomorphisms `e i` followed by `T.allPlaceTensorEquiv` (`blockTensorEquiv_tmul_tprod`). If every `e i` is a block model, changing the block vector at the place `i` by `gkRep k` or by `gkLie Z` changes the cusp form by the local compact action of `k` or the local Lie action of `Z` (`blockTensorEquiv_compact`, `blockTensorEquiv_lie`, from `fullTensorEquiv_compact` and `fullTensorEquiv_lie`).
- `cuspSlot T e a x i y` sends a block vector `u` at the place `i` to `placeSlot T i y` of the cusp form `blockTensorEquiv T e (a ⊗ ⨂_j x'_j)`, where `x'` is `x` with entry `u` at `i` (`cuspSlot_apply`). Its values are smooth (`contMDiff_cuspSlot`). For block models it satisfies the compact law (`cuspSlot_compact`) and the derivative law (`cuspSlot_derivative`) required by `isLeviRealization_productRealization`.

## The joint realization

The data are blocks `π i : Blocks (placeField i) (blockShape r t)` at every infinite place and block isomorphisms `e₀ i`, `e₁ i` from the first and second blocks at `i` to the source subspaces of `T₀` and `T₁`.

- `PairFinite T₀ T₁` is the tensor product `A₀ ⊗ A₁` of the two finite parts.
- `pairRegroup` regroups the joint coefficients `(A₀ ⊗ A₁) ⊗ ⨂_i ((π i 0)_K ⊗ (π i 1)_K)` as `(A₀ ⊗ ⨂_i (π i 0)_K) ⊗ (A₁ ⊗ ⨂_i (π i 1)_K)` (`pairRegroup_tmul_tprod`).
- `cuspidalJointRealization e₀ e₁` is the cusp-form joint realization `Θ`. On a pure tensor `(a₀ ⊗ a₁) ⊗ ⨂_i (x_{i,0} ⊗ x_{i,1})` and a family `m` of Levi elements at the infinite places (`cuspidalJointRealization_tmul_tprod`), it is

  `φ₀(ι_∞((m_{i,0})_i)) · φ₁(ι_∞((m_{i,1})_i))`, where `φ_b = blockTensorEquiv T_b e_b (a_b ⊗ ⨂_i x_{i,b})`.

- `pairSlot` collects the two cusp-form slot maps at the place `i`. `slotRealization_cuspidalJoint` shows that on pure coefficients the slot map of `Θ` at `i` is `productRealization` of these two maps.
- `isJointRealization_cuspidalJoint`: if all `e₀ i` and `e₁ i` are block models, then `Θ` is a joint realization. By `isJointRealization_of_tprod` and induction on the finite tensor, only pure coefficients need to be treated. There the slot map is a product realization of cusp-form slot maps, which satisfy the three conditions of `isLeviRealization_productRealization`.

## Mathematical origin

The construction follows C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989). In §II.1, pp. 643–644, an induced section from the Levi `GL_{r+1} × GL_{t+1}` is described in the compact picture, as a function with values in the space of cusp forms on the Levi. In the Appendix, p. 668, a globally induced section is evaluated as a scalar function at the identity of the Levi. On p. 671 (after Lemma 1) the globally induced representation is identified with a restricted tensor product of local induced representations. The corresponding decomposition used here is `allPlaceTensorEquiv` (module `CuspidalPlaceTensorDecomposition`): the space of a cuspidal realization is the tensor product of its finite part with irreducible local components at all infinite places, so every cusp form is a finite sum of tensors of a finite vector and local vectors. The cusp-form joint realization is a derived construction: it is the scalar evaluation of a pair of cusp forms at archimedean Levi points, written through local block models at the infinite places, and the joint realization laws express that the local compact and Lie actions of the cusp forms are right translations and right derivatives of these evaluations. [Original article](https://doi.org/10.24033/asens.1595)
