# The Néron mapping property from extension of points over ramification index one

The module `Langlands.AbelianScheme.WeakNeronMappingPropertyOfPointExtension` proves two
results over a discrete valuation ring `R` with fraction field `K`. First, a separated
`R`-scheme `W` locally of finite type has the weak Néron mapping property
`Langlands.AbelianScheme.WeakNeronMappingProperty R K w` when its points extend as
follows. Let `O` be a discrete valuation ring of ramification index one over `R`, with
fraction field `F`. Every point of `W` with values in `F` lying over the generic point of
`Spec O` must extend to a point with values in `O`. Second, a smooth separated
`R`-scheme with a relative group law and the weak Néron mapping property has the Néron
mapping property `NeronModelInfra.NeronUniqueExtension R K f`.

## Source and licence

Bosch, Lütkebohmert and Raynaud, *Néron Models* (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`). The paragraph after the proof of §7.2,
Theorem 1 (printed p. 177) runs as follows. For every `R''` of ramification index 1 the
map `X(R'') → X(K'')` is surjective. Taking for `R''` the local ring of a smooth scheme
`Z'` at a generic point of its special fibre, `X ⊗_R R'` satisfies the weak Néron
property. A group scheme with the weak Néron property then satisfies the Néron mapping
property by the extension argument of §4.4, Theorem 1 (Weil's extension theorem, printed
p. 109). The two theorems of this module are these two steps. That the local rings of a
smooth `R`-scheme at the generic points of its special fibre have ramification index one
over `R` is §3.6, Definition 1 and the remark after it (printed p. 78), as proved in the
Library module `Langlands.AlgebraicGeometry.SmoothDvrStalkRamification`.

The Lean proofs adapt the Library module
`Langlands.AbelianScheme.WeakNeronMappingPropertyOfLifting`, itself adapted from the
Anthropic Lean formalization of Fermat's Last Theorem, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (literature ID
`anthropic-flt-complete-lean-source-6e837e75`). They also adapt the file
`P2M/Sol/S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact.lean`
of that formalization, whose port is the Library module
`Langlands.AnthropicFLT.P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_genericFibreRestrict_surjective_of_quasiCompact`.
The FLT files are licensed under the Apache License, Version 2.0, Copyright 2026
Anthropic, PBC; the `LICENSE`, `NOTICE` and `ATTRIBUTION.md` files are in
`licenses/Anthropic-FLT/`. The Lean file carries the modification notice.

- In `WeakNeronMappingPropertyOfLifting` the local extension at a generic point `η` of the
  closed fibre has two steps. The valuative criterion for a proper `R`-scheme `X`
  extends the morphism at the generic point to `Spec 𝒪_{U₀,η}`. A lifting hypothesis
  then lifts it along `h : W ⟶ X`, which is an isomorphism on generic fibres. The proof
  here obtains the local extension from `RamificationIndexOnePointExtension R w`, applied
  to the stalk `𝒪_{U₀,η}` and its fraction field, the function field of `U₀`. The
  rest of the local argument, the affine neighbourhood reduction and the gluing
  follow `WeakNeronMappingPropertyOfLifting`.
- In the FLT surjectivity file, the target is an abelian scheme. Its extension on an open
  subscheme comes from the valuative criterion, and the extension to the whole test
  scheme from the group law. The proof here takes the open extension from the weak
  Néron mapping property and uses the relative group law
  (`GoodReductionJacobian.RelativeGroupLaw`) to extend it to the whole smooth test scheme.

## Declarations

All declarations are in the namespace `Langlands.AbelianScheme.WeakNeronPointExtension`.

- `RamificationIndexOnePointExtension R w` for a local ring `R` and `w : W ⟶ Spec R`. Let
  `O` be any discrete valuation ring in the same universe with a local homomorphism
  `R → O` satisfying `IsRamificationIndexOne R O`, and `F` its fraction field. Then every
  `a : Spec F ⟶ W` with `a ≫ w = Spec(O → F) ≫ Spec(R → O)` has the form
  `Spec(O → F) ≫ l` for some `l : Spec O ⟶ W` with `l ≫ w = Spec(R → O)`.
- `exists_nhds_extension_of_quasiCompact` and `exists_nhds_extension` apply when `w` is
  locally of finite type and separated with `RamificationIndexOnePointExtension R w`. Let
  `t : T ⟶ Spec R` be smooth, `uK` a morphism of generic fibres from `T` to `W` over
  `Spec K`, and `η` a generic point of the closed fibre of `T`. Then there are an open
  `U ∋ η` of `T` and a morphism `U ⟶ W` over `Spec R` whose generic fibre is the
  restriction of `uK`. The first lemma assumes `t` quasi-compact.
- `weakNeronMappingProperty_of_pointExtension` proves `WeakNeronMappingProperty R K w`
  under the hypotheses on `w` above.
- `neronUniqueExtension_of_weakNeronMappingProperty` applies to `f : A ⟶ Spec R` smooth and
  separated with a relative group law `G`. Given `WeakNeronMappingProperty R K f`,
  it proves `NeronUniqueExtension R K f`.

## Proofs as implemented

`exists_nhds_extension_of_quasiCompact`. As in `WeakNeronMappingPropertyOfLifting`, the
scheme `T` is noetherian and reduced, and its stalk at `η` is a discrete valuation ring.
The open `U₀` is the complement of the irreducible components of `T` not passing through
`η`. It is an integral scheme containing `η` and the generic point `ξ` of the unique
component through `η`. On the dense open `D` of points of `U₀` in the generic fibre,
`uK` defines a partial map `f₀ : U₀ ⇢ W`. By `SmoothDvrStalk.stalk_isRamificationIndexOne`
the stalk `O = 𝒪_{U₀,η}`, with the algebra structure of `SmoothDvrStalk.stalkStructureMap`,
has ramification index one over `R`. The function field of `U₀` is its fraction field.
The point `f₀.fromFunctionField` lies over `Spec(O → F) ≫ Spec(R → O)`. This is checked
through `Scheme.Opens.fromSpecStalkOfMem_ι` and
`Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc`, using
`SmoothDvrStalk.fromSpecStalk_comp` for the structure map of the stalk. The hypothesis
`RamificationIndexOnePointExtension` gives `l : Spec O ⟶ W` over `Spec R` restricting to
`f₀.fromFunctionField`. By `WeakNeronLifting.mem_domain_toRationalMap_of_lift`, `η`
lies in the domain of the rational map of `f₀`. The partial map on that domain lies over
`Spec R`, since it agrees with `f₀` on the dense open `D`. Its image in `T` is the
required neighbourhood, and its generic fibre is checked on the two projections of the
fibre product.

`exists_nhds_extension`. Restrict to an affine open neighbourhood `T₀` of `η`, apply the
previous lemma there, and transport the open and the morphism along `T₀ ⟶ T`
(`Scheme.Hom.isoImage`), exactly as in `WeakNeronMappingPropertyOfLifting`.

`weakNeronMappingProperty_of_pointExtension`. For each irreducible component of the
closed fibre of `T`, apply `exists_nhds_extension` at its generic point. Together with
the morphism given by `uK` on the generic fibre of `T`, these local morphisms are defined
on the opens of a cover of their union `V`. They agree on overlaps by
`NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated`, and glue to
`v : V ⟶ W` over `Spec R` with generic fibre the restriction of `uK`. This is the gluing
argument of `WeakNeronMappingPropertyOfLifting` with the new local lemma.

`neronUniqueExtension_of_weakNeronMappingProperty`. Injectivity of restriction to generic
fibres is `NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated`: a
smooth test scheme is flat and `f` is separated. For surjectivity, take a morphism `uK`
of generic fibres from a smooth `T`. The weak Néron mapping property gives an open
`V ⊆ T`, containing the generic fibre and meeting every component of the closed fibre,
and `v : V ⟶ A` over `R` extending `uK`. The proof applies the Library's FLT ports of
Weil's extension argument in order,
`GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension`,
then `GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension`.
They extend `v` to `φ : T ⟶ A` over `R` with `V.ι ≫ φ = v`. The generic fibre of `T`
factors through `V` (`IsOpenImmersion.lift`), because its points do not lie over the
closed point. So the generic fibre of `φ` is that of `v`, which is `uK`.
