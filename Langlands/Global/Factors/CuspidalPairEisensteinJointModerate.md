# Moderate growth of the joint realization of a pair of cusp forms

The multi-place integrability theorem `exists_isSlotIntegrable` (module `TransportIntegrability`) applies to a joint realization whose slot maps all have moderate growth with one exponent `c₀` (`IsModerateRealization`). This module names that hypothesis (`IsModerateJoint`) and proves it for the cusp-form joint realization `cuspidalJointRealization` (module `CuspidalPairEisensteinJointRealization`), with one exponent for all places, all fixed data and all block models. Apart from the predicate `IsModerateJoint` the module contains theorems only.

## Generic lemmas and the predicate `IsModerateJoint`

These are in the namespace `Langlands.NormalizedIntertwining.Archimedean`.

- `IsModerateRealization.add` and `IsModerateRealization.smul`: moderate growth with a fixed exponent `c₀` is stable under sums and scalar multiples of realizations. The constants add, or are multiplied by the norm of the scalar.
- `isModerateRealization_productRealization`: let `f b` be linear maps from the `K`-finite vectors of the blocks `π b` to functions on `GL_{n_b}(𝕜)`. Suppose that for a fixed `c ≥ 0` every value `f b u` is bounded by `C · ‖g‖_H^c`, where `‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` is the Library's `unitHeight` and `C` may depend on `b` and `u`. Then `productRealization f` has moderate growth with exponent `c · B.length`, the exponent times the number of blocks. On a pure tensor the value at `m` is a product of one factor for each block. Each block entry `m_b` has height at most the height of the embedded Levi element (`unitHeight_leviComponent_le`). The general vector is a finite sum of pure tensors.
- `slotRealization_of_tprod`: let `P` be a property of one-place maps that is stable under sums and scalar multiples. If `P` holds for every slot map of a linear map `Θ` on joint coefficients whose fixed coefficient vectors are all pure tensors, then it holds for all slot maps of `Θ`. The proof is the induction over the finite set of places with a coefficient vector that is not a pure tensor, as in `isJointRealization_of_tprod`. It uses that the slot maps are additive and homogeneous in each fixed coefficient vector at another place (`slotRealization_update_add`, `slotRealization_update_smul`); the coefficient vector at the slot place itself does not enter (`slotRealization_congr`).
- `IsModerateJoint Θ c₀` (definition) says that every slot map `slotRealization Θ i c w m` of a linear map `Θ` on joint coefficients, at every place `i`, for every vector `c` of `W`, all fixed coefficient vectors `w` and every fixed joint Levi point `m`, has moderate growth with exponent `c₀` (`IsModerateRealization`). It is exactly the hypothesis on `Θ` in `exists_isSlotIntegrable`.

## Determinant bounds at one infinite place

These are in the namespace `Langlands.Global.CuspidalPairEisenstein`. Here `i` is an infinite place, `placeField i` is `ℝ` or `ℂ`, and `ι_i = (placeModel i).inclusion n` places an element of `GL_n(placeField i)` into `GL_n(𝔸_F)` with identity components elsewhere.

- `absDet_inclusion`: the idelic absolute value `absDet F n (ι_i a)` of the determinant equals the normalized absolute value `normalizedDeterminantAbs` of `det a` at the place: `|det a|` at a real place and `|det a|²` at a complex place. The real case is `determinantNorm_ofInfinite_realPlaceGL` and the complex case is `detNorm_complexPlacePoint`.
- `absDet_rpow_inclusion_le`: for every real `β`,

  `absDet F n (ι_i a)^β ≤ (n!²)^{|β|} · ‖a‖_H^{2n|β|}`.

  Both `absDet F n (ι_i a)` and its inverse, which is the value at `a⁻¹`, are at most `n!² · ‖a‖_H^{2n}`. This follows from the bound of the normalized determinant absolute value by a power of the height (from the module `InducedHeightGrowth`) and from `[placeField i : ℝ] ≤ 2`. A positive number `y` with `y ≤ X` and `y⁻¹ ≤ X` satisfies `y^β ≤ X^{|β|}`.

## Cusp forms and the joint realization

The setting is that of the module `CuspidalPairEisensteinJointRealization`: `T`, `T₀` and `T₁` are cuspidal realizations (`CuspidalOperatorRealization`), and the adele quotient `𝔸_F / F` is compact (`CompactSpace (AdeleQuotient F)`).

- `exists_placeSlot_bound`: there is an exponent `c ≥ 0`, depending only on `T`, such that for every place `i`, every family `y` of entries at the infinite places and every cusp form `v`, the one-place slot `placeSlot T.realization i y v` is bounded by `C · ‖g‖_H^c` for a constant `C`. An irreducible realization has a central character (`existsUnique_hasCentralCharacter`). So the central power bound `exists_norm_evaluate_le_rpow` (module `CuspCentralBound`) gives one `β` with `|v(x)| ≤ C_v · absDet(x)^β` on `GL_{r+1}(𝔸_F)`. The slot evaluates `v` at `ι_i(g) · x₁`, where `x₁` is the joint inclusion of `y` with entry `1` at `i` (`jointInclusion_update`). The determinant absolute value is multiplicative, and `absDet_rpow_inclusion_le` bounds the factor at `ι_i(g)`. The exponent is `c = 2(r+1)|β|`.
- `exists_bound_rpow_mono`: a bound `C · ‖g‖_H^c` gives a bound `C' · ‖g‖_H^{c'}` for every `c' ≥ c`, since the height is at least `1`.
- `exists_cuspSlot_bound`: the same exponent bounds the cusp-form slots `cuspSlot T e a x i y`, for all block models `e`, finite parts `a`, block vectors `x`, places `i` and fixed entries `y`, because these slots are one-place slots of cusp forms (`cuspSlot_apply`).
- `exists_isModerate_cuspidalJoint`: there is one exponent `c₀` such that, for all blocks `π` and all block isomorphisms `e₀`, `e₁`, the realization `cuspidalJointRealization e₀ e₁` satisfies `IsModerateJoint` with exponent `c₀`, that is, every slot map of it has moderate growth with exponent `c₀`. With `c_0'`, `c_1'` the exponents of `exists_cuspSlot_bound` for `T₀` and `T₁`, the exponent is `c₀ = 2 · max(c_0', c_1')`, the maximum times the number of blocks. By `slotRealization_of_tprod` only pure fixed coefficient vectors need to be treated, and by induction on the finite tensor `PairFinite T₀ T₁` only pure finite parts `a₀ ⊗ a₁`. There the slot map is the product realization of the two cusp-form slots (`slotRealization_cuspidalJoint`), and `isModerateRealization_productRealization` applies.

## Mathematical origin

The context is C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §II.1, pp. 643–644, where the induced sections are described in the compact picture as functions with values in the cusp forms of the Levi `GL_{r+1} × GL_{t+1}`, which have moderate growth. The input is the standard fact that a cusp form with a central character is bounded modulo the centre, in the form of the Library's central power bound `exists_norm_evaluate_le_rpow`. The predicate and the statements of this module are derived: they express the moderate growth of the cusp forms at the infinite places through the slot maps of the joint realization, in the form required by the integrability theorem `exists_isSlotIntegrable`. [Original article](https://doi.org/10.24033/asens.1595)
