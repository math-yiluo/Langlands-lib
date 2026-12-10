# The compact Cartan character formula on the identity component of a connected group

Let `R` be a linear real reductive group on `H` and `R.identityComponent` its structure on the
identity component `H⁰` (Wallach 1988, §2.1.1, printed p. 42). The two structures have the same
Lie algebra in `𝔸` (`identityComponent_lieAlgebra`). The module
`IdentityComponentCompactCartanFormula` compares the data in the predicate
`IsCompactCartanCharacterFormula` (stated in `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`)
for `H⁰` and for `H`. Its main theorem, `isCompactCartanCharacterFormula_of_identityComponent`,
moves the formula from `H⁰` to `H` when `H` is connected.

This is internal bookkeeping between two structures on the same group, not a result from the
literature: when `H` is connected, `H⁰ = H`. The work is to match the subgroups, Weyl groups and
Lie algebras that the two structures build separately.

## The identifications

Let `𝔱` be a Lie subalgebra of the Lie algebra of `H⁰`.

- `identityComponentLieAlgebraEquiv`: the Lie algebras of `H⁰` and `H` are isomorphic as real
  Lie algebras, by the identity of `𝔸`. `identityComponentLieAlgebraEquiv_adjoint`: for
  `g ∈ H⁰`, `Ad(g)` is the same map for both structures. `identityComponentLieEquiv_mem_center_iff`:
  the isomorphism preserves the centres.
- `finrank_identityComponent_pSpace` and `finrank_identityComponent_lieSplitComponent`: the
  spaces `𝔭` have the same dimension for `H⁰` and `H`. So do the split central parts
  `𝔞_G = 𝔭 ∩ 𝔷(𝔤)`. Each pair consists of images of each other under the linear isomorphism.
  The sign `(-1)^((dim 𝔭 - dim 𝔞_G)/2)` in the formula is therefore the same for both.
- `identityComponentComplexEquiv`: the base change to `ℂ` of the isomorphism of the real Lie
  algebras. `identityComponentComplexEquiv_lie`: it respects the bracket, because it agrees with
  the Lie algebra map `LieAlgebra.ExtendScalars.map`.
  `identityComponentComplexEquiv_complexAdjoint`: it intertwines the complexified adjoint
  actions of `g ∈ H⁰`. Both are checked on pure tensors.
- `identityComponentSubalgebra 𝔱`: the subalgebra `𝔱` read in the Lie algebra of `H`, with the
  same elements of `𝔸`. `identityComponentSubalgebraEquiv` is the linear isomorphism
  `𝔱 ≃ identityComponentSubalgebra 𝔱`, and `identityComponentSubalgebraLieEquiv` is the same map
  as an isomorphism of Lie algebras.
- `isCartanSubalgebra_identityComponentSubalgebra`: if `𝔱` is a Cartan subalgebra (nilpotent
  and self-normalizing) of the Lie algebra of `H⁰`, then `identityComponentSubalgebra 𝔱` is
  one of the Lie algebra of `H`. Nilpotency passes through the Lie algebra isomorphism
  (`LieEquiv.nilpotent_iff_equiv_nilpotent`). The normalizers correspond because both brackets
  are the commutator of `𝔸`. `isCompactCartan_identityComponentSubalgebra`: the same holds for
  compact Cartan subalgebras, since the involution `†` of `𝔸`, which defines `𝔨`, is the same
  for both structures.
- `identityComponent_mem_compactCartanSubgroup_iff` and `identityComponentCompactCartanEquiv`:
  the compact Cartan subgroup of `𝔱` for `H⁰` and the compact Cartan subgroup of
  `identityComponentSubalgebra 𝔱` for `H` are the same subgroup of `H`. Both are defined as the
  elements of the identity component that fix `𝔱` under `Ad`, and every element of `H⁰` lies in
  the identity component of `H⁰` (`mem_connectedComponentOfOne_identityComponent`). The inverse
  identification is continuous (`continuous_identityComponentCompactCartanEquiv_symm`).
- `identityComponent_mem_weylNormalizer_iff` and `identityComponentWeylNormalizerEquiv`: the
  normalizers of these subgroups in the identity components are the same subgroup of `H`.
  `identityComponentWeylNormalizerEquiv_ker`: the identification carries centralizer to
  centralizer. So `identityComponentCompactWeylGroupEquiv` identifies the compact Weyl groups,
  and `identityComponentCompactWeylGroupEquiv_mk` states its value on a coset.

## The proof of `isCompactCartanCharacterFormula_of_identityComponent`

Let `H` be connected. Let `λ` be a form and `Δ` a set of forms on `𝔱`, and let `Θ` be a function
on `H`. Suppose `g ↦ Θ(g)` on `⁰(H⁰)` satisfies `IsCompactCartanCharacterFormula 𝔱 λ Δ` for
`R.identityComponent`. This gives characters `ξ_w`, coefficients `d_w` and root characters
`ζ_α`. Write `E` for the identification of `𝔱` with `identityComponentSubalgebra 𝔱`, `e_B` for
the identification of the compact Cartan subgroups, and `e_W` for the identification of the
compact Weyl groups. The data for `R` are:

- `ξ'_w = ξ_{e_W⁻¹ w} ∘ e_B⁻¹`;
- `d'_w = d_{e_W⁻¹ w}`;
- `ζ'_β = ζ_{β ∘ E} ∘ e_B⁻¹`.

The form is `λ ∘ E⁻¹`, and the set of forms is the image of `Δ` under `α ↦ α ∘ E⁻¹`.

1. The characters `ξ'_w` are continuous, since `ξ_w` and `e_B⁻¹` are.
2. Let `n₁` be in the normalizer for `H`, with representative `n = e_N⁻¹ n₁` for `H⁰`. Then
   `e_W⁻¹` of the class of `n₁` is the class of `n` (`identityComponentCompactWeylGroupEquiv_mk`).
   The conditions that `Ad(n)` and `Ad(n)⁻¹` preserve `𝔱` follow from those for `n₁`, because
   `Ad` is the same map.
   - The differential of `ξ'_{n₁}` is the differential of `ξ_n` read through `E`. The form
     `ρ` of the image of `Δ` is `ρ(Δ) ∘ E⁻¹` (`rho_image_comp_of_surjective`).
   - `d'_{n₁} = d_n = det(Ad(n)|𝔱)`. The restriction of `Ad(n₁)` to
     `identityComponentSubalgebra 𝔱` is `E ∘ Ad(n)|𝔱 ∘ E⁻¹`, so the two determinants agree
     (`LinearMap.det_conj`).
3. Let `β = α ∘ E⁻¹` with `α ∈ Δ`. Then `β ∘ E = α`. A root vector for `-β` in the complexified
   Lie algebra of `H` is carried by `identityComponentComplexEquiv⁻¹` to a root vector for `-α`
   for `H⁰`, since the bracket is respected. The root-character identity for `ζ_α` then
   transfers through `identityComponentComplexEquiv_complexAdjoint`.
4. Let `g ∈ ⁰H` lie in the compact Cartan subgroup and be regular. Then `g` lies in `H⁰`. It
   also lies in `⁰(H⁰)`: a continuous character `χ` of `H⁰` gives the continuous character
   `χ ∘ ι⁻¹` of `H`, where `ι : H⁰ → H` is the inclusion, an isomorphism of topological groups
   because `H` is connected (`identityComponentContinuousMulEquiv`). This is the only use of
   connectedness. The element `g` is regular for `H⁰` (`isRegular_identityComponent_iff`). The
   formula for `H⁰` at `g` becomes the formula for `H` in three steps:
   - the sign agrees by the dimension equalities;
   - the product over `Δ` is reindexed by the injective map `α ↦ α ∘ E⁻¹` (`finprod_mem_image`);
   - the sum over the compact Weyl group is reindexed by `e_W⁻¹` (`finsum_comp_equiv`).
