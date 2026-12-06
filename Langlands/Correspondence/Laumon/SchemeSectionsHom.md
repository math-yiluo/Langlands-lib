# Derived sections as morphisms on a scheme, and their restriction

This module generalizes `pointSectionsHomEquiv` (module `PointStalkHom`) from
points to arbitrary schemes, and develops the restriction of such morphisms
along scheme morphisms together with its compatibility with arithmetic actions.
It contains auxiliary constructions and lemmas only; it states no result of the
literature.

## Sections as morphisms

For a scheme `Y` with structure map `π : Y ⟶ Spec ℤ`, write
`Lπ*(Λ[-n])` (`schemeSectionsUnit`) for the pullback of the degree-zero regular
module on `Spec ℤ` shifted by `-n`, and `Hⁿ(RΓ(Rπ_* P))`
(`schemeSectionsCohomology`) for the `n`-th cohomology of the derived coefficient
sections of a complex `P` on `Y`. `schemeSectionsHomEquiv` identifies the second
additively with the morphisms `Lπ*(Λ[-n]) ⟶ P`. It is built exactly as
`pointSectionsHomEquiv`: `specZSectionsAddEquiv` at `Rπ_* P`, then the shift
adjunction and the adjunction `Lπ* ⊣ Rπ_*`.

`schemeSectionsHomEquiv_map` describes the map induced by any
`ψ : Rπ_* P ⟶ Rπ'_* P'` between direct images from two schemes: it is the
composition with `ψ` through the two adjunctions. Hence
(`bijective_schemeSectionsHom_comp`) this composition is bijective on morphisms
out of `Lπ*(Λ[-n])` whenever derived coefficient sections invert `ψ`; the
cohomology map of an isomorphism is bijective, and the two identifications are
bijective.

## Restriction along a morphism

For `f : Y' ⟶ Y`, `schemeSectionsRestrict f` sends `w : Lπ*(Λ[-n]) ⟶ Q` to the
comparison `Lπ'*(Λ[-n]) ≅ Lf* Lπ*(Λ[-n])` (from `f ≫ π = π'`) followed by
`Lf*(w)`. It is additive (`schemeSectionsRestrictHom`), compatible with
composition on the target (`schemeSectionsRestrict_comp`) and with
precomposition by the pullback of an endomorphism of `Λ[-n]`
(`schemeSectionsRestrict_precomp`, by naturality of the comparison).

- `schemeSectionsRestrict_restrict`: restricting along `b` and then `a` is
  restricting along `a ≫ b`, followed by the composition isomorphism
  `L(a ≫ b)* ≅ Lb* ⋙ La*`. The proof combines the coherence
  `leftDerivedUpperStarCompOfEq_hom_app_assoc` with naturality of the
  composition isomorphism.
- `schemeSectionsRestrict_restrict_of_comm`: for a commuting square
  `f ≫ s = s' ≫ f`, restriction along `s` then `f` equals restriction along `f`
  then `s'`, followed by `pullbackSquareComparison` of the square. This follows
  from the previous item and the formula `pullbackSquareComparison_hom_app`.
- `schemeSectionsRestrict_action`: in the same situation, for a map
  `e : Ls* Q ⟶ Q`, restriction along `f` sends `(w restricted along s) ≫ e` to
  `(restriction of w along f, restricted along s') ≫ θ ≫ Lf*(e)`, where `θ` is the
  pullback comparison of the square. Arithmetic actions on stalk cohomology have
  the form `w ↦ (w restricted along s) ≫ e`, so this transports such actions.
- `schemeSectionsRestrict_eq_homEquiv`: under the adjunctions, restriction along
  `r` is the composition with `Rπ_*` of the unit of `Lr* ⊣ Rr_*` followed by the
  composition isomorphism `Rπ_* Rr_* ≅ Rπ'_*` (`rightDerivedLowerStarComp`). The
  proof is the abstract adjunction identity
  `homEquiv_symm_homEquiv_comp_conjugateIsoEquiv_hom_app`, applied to the
  conjugate isomorphism that defines `rightDerivedLowerStarComp`, together with
  `homEquiv_comp_unit`.
- `bijective_schemeSectionsRestrict`: restriction along `r` into `Lr* Q` is
  bijective whenever derived coefficient sections invert `Rπ_*` of the unit
  `Q ⟶ Rr_* Lr* Q`. The proof rewrites restriction by
  `schemeSectionsRestrict_eq_homEquiv` and applies
  `bijective_schemeSectionsHom_comp`; the other two factors (the composition
  isomorphism and an `eqToHom`) are isomorphisms.
- `bijective_schemeSectionsRestrict_restrict`: restricting along `b` and then
  along `a` is bijective whenever restricting along `a ≫ b` is, since by
  `schemeSectionsRestrict_restrict` the two differ by postcomposition with the
  composition isomorphism `L(a ≫ b)* Q ≅ La* Lb* Q`.

## The adjoint step along a morphism

For `j : Y' ⟶ Y` and a complex `P` on `Y'`, `schemeSectionsCounit j` sends
`v : Lπ_Y*(Λ[-n]) ⟶ Rj_* P` to its restriction along `j` followed by the counit
`Lj* Rj_* P ⟶ P`. Under the adjunctions it is the composition with the
composition isomorphism `Rπ_Y* Rj_* ≅ Rπ_{Y'}*`
(`homEquiv_schemeSectionsCounit`, from the abstract identity
`homEquiv_comp_map_comp_counit`), so it is a bijection with explicit inverse
`schemeSectionsLift` (`schemeSectionsCounit_lift`, `schemeSectionsLift_counit`,
`schemeSectionsCounit_injective`); `bijective_schemeSectionsLift` records that
`schemeSectionsLift` is bijective. Both directions commute with precomposition
by the pullback of an endomorphism of `Λ[-n]` (`schemeSectionsCounit_precomp`,
`schemeSectionsLift_precomp`).

`schemeSectionsCounit_action` transports actions through the adjoint step: for
endomorphisms `g` of `Y'` and `t` of `Y` with `g ≫ j = j ≫ t`, and the base change
morphism `β : Lt* Rj_* ⟶ Rj_* Lg*` (the mate of the pullback comparison
`Lj* Lt* ≅ Lg* Lj*` of the square), the adjoint step sends
`(v restricted along t) ≫ β ≫ Rj_*(e)` to
`(adjoint step of v, restricted along g) ≫ e`. The diagram chase is the abstract
lemma `comp_counit_eq_of_restrict`, which uses the counit identity of the mate
(`mateEquiv_counit`), naturality of the counit, and the compatibility of
restriction along commuting squares. `schemeSectionsLift_action` is the same
statement for the inverse step.

## Implementation note

The abstract lemma `comp_counit_eq_of_restrict` takes the compatibility of
restrictions as a hypothesis for every target object, not only for the object
at which it is used. It is applied with
`fun w ↦ schemeSectionsRestrict_restrict_of_comm ...`, so that Lean's kernel never
has to compare two different spellings of the same object under an application
of the components of `pullbackSquareComparison`; with the specialized hypothesis
the kernel check unfolds `pullbackSquareComparison` and does not terminate in
practice.
