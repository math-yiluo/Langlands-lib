# Roots of `Ĥ` are roots of `Ĝ` with the same coroots, Weil-type group: proof

Module `Langlands.Endoscopy.TransferFactor.WeilRootCorrespondenceProof`.

This module proves `Weil.EndoscopicRootCorrespondenceStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements`) as
`Weil.endoscopicRootCorrespondenceViaRootForm`. For data satisfying `Weil.IsQuasiSplitTransferData` and a
root index `j` of the pinning of `H`, it gives a root index `i` of the pinning of `G` with
`ℓ(β_j^∨) = α_i^∨` and `⟨α_i, ℓ y⟩ = ⟨β_j, y⟩` for every cocharacter `y` of the pinned torus of
`H`.

Source: Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§1.2–1.3. There `Ĥ` is identified with a subgroup of `Ĝ` sharing the maximal torus `T̂_H = T̂`, so
every root of `Ĥ` with respect to `T̂` is a root of `Ĝ`, with the same coroot. The Lean proof
follows this argument. It gets the pairing from a Weyl group element of `Ĝ` and the
Weyl-invariant form of the root datum of `Ĝ`. It does not use the `SL_2` attached to a root.

## Coroots

`IsCompatibleDualTori.positive` (the condition `ξ(B̂_H) ⊆ B̂`) says that `ℓ` carries the coroot of
every positive root of `H` to a coroot of `G`. The lemma `exists_coroot_eq` extends this to all
roots. A root that is not positive is `-j` of a positive root `j` (`RootPairing.Base.IsPos.or_neg`).
Then `β_{-j}^∨ = -β_j^∨` and `-α_{i'}^∨ = α^∨_{s_{i'}(i')}` (`RootPairing.coroot_eq_neg_iff`).

## The Weyl element

Let `Ĝ` and `Ĥ` be the pinned complex dual groups of the data, with matrix tori
`j_G = Ĝ.torusEmbedding` and `j_H = Ĥ.torusEmbedding`. The data give three facts:

- `j_H ∘ ℓ^∨ = j_G` (`IsCompatibleDualTori.torus`);
- the L-group of `H` lies in that of `G` (`EndoscopicDatum.le`);
- the matrix torus of `Ĝ` is its own centralizer in `Ĝ` (`IsDualGroupData.centralizer_le`, from
  the `IsLGroupSplitting` component of `dualG`).

From these:

1. `exists_torusEmbedding_eq`: the matrix torus of `Ĥ` lies in that of `Ĝ`. A matrix `j_H(s)`
   lies in `Ĝ` and commutes with `j_G(t) = j_H(t ∘ ℓ)`, so it lies in the image of `j_G`.
2. The root datum of the pinning of `Ĥ` is the root datum of `Ĥ` (`IsRootDatumOf`). So the root
   of `Ĥ` matching `β_j^∨` has a point `n` of `Ĥ` that normalizes the pinned torus and acts on its
   characters by the reflection in that root. Through `Ĥ.datum`, this action on the cocharacters
   `Y_H` of `H` is the coreflection `r = s_{β_j}` of `P_H`, where `r(y) = y - ⟨β_j, y⟩ β_j^∨`
   (`coreflectionHom`, `weightEquiv_characterAut_of_reflection`).
3. `exists_weylGroup_of_normalizingPoint`: the matrix `N` of `n` lies in the dual group of `G`.
   So `N = Ĝ.matrix m` for a point `m` of `Ĝ` (`PinnedDualGroup.dual_eq`).
   - `N` and `N⁻¹` conjugate the common matrix torus into itself (`exists_conj_torusEmbedding`,
     `inv_conj_torusEmbedding` and step 1). Hence `m` normalizes the pinned torus of `Ĝ`
     (`mem_normalizerPoints_of_matrix`, built on
     `Langlands.Geometry.Building.mem_normalizerPoints_of_conj`).
   - `AlgebraicFundamentalGroup.IsNormalizingPoint.exists_weylGroup` then gives `w` in the Weyl
     group of the root datum `R` of the pinning of `Ĝ`, acting on characters as `m` does.
   - Write `e = Ĝ.datum.weightEquiv : X^*(T̂_Ĝ) ≅ Y_G` and `f_G = e ∘ w ∘ e⁻¹` on `Y_G`. Then
     `N⁻¹ j_G(t) N` equals both `j_G(t ∘ f_G)` and `j_H(t ∘ ℓ ∘ r)`, the second by step 2. Since
     `j_H` is injective, `t(f_G(ℓ y)) = t(ℓ(r y))` for every `t : Y_G → ℂ^×`.
   - Characters `Y_G → ℂ^×` separate the points of `Y_G` (`eq_of_forall_units`, using the perfect
     pairing of `P_G` and the character `2^{⟨x, ·⟩}`). So `w(e⁻¹(ℓ y)) = e⁻¹(ℓ(r y))`.

## The pairing

`pairing_eq_of_equiv` combines the two parts. Put `a = Ĝ.datum.indexEquiv⁻¹(i)`, so that
`e(α_a) = α_i^∨` and `α_a^∨ = e^∨(α_i)` (`RootPairing.Hom.root_weightMap_apply`,
`RootPairing.Hom.coroot_coweightMap_apply`). With `λ = e⁻¹ ∘ ℓ`, the element `w` acts by
`w(λ y) = λ y - ⟨β_j, y⟩ α_a`, and `λ(β_j^∨) = α_a`. The lemma `pairing_eq_of_weylGroup` gives
`⟨λ y, α_a^∨⟩ = ⟨β_j, y⟩`:

- for `z = 2y - ⟨β_j, y⟩ β_j^∨`, the element `w` fixes `λ z` and sends `α_a` to `-α_a`;
- the canonical form `RootForm` of `R` is Weyl-invariant (`rootForm_weylGroup`), so
  `RootForm(λ z, α_a) = 0`;
- polarization (`RootPairing.rootForm_self_smul_coroot`,
  `RootPairing.toLinearMap_apply_apply_Polarization`) and `RootForm(α_a, α_a) ≠ 0`
  (`rootForm_root_self_ne_zero`) give `⟨λ z, α_a^∨⟩ = 0`, which is the claim.

`RootPairing.Equiv.toLinearMap_weightEquiv` turns `⟨λ y, α_a^∨⟩` into `⟨α_i, ℓ y⟩`.
