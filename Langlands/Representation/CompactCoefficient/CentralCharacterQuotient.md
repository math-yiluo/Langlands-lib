# Irreducible subquotients that are projective and injective with a central character

Module
`Langlands.Representation.CompactCoefficient.CentralCharacterQuotient`,
namespace `Langlands.CentralCharacterQuotient`.

Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups. I*
(Ann. Sci. ÉNS 1977), 2.4 (b) (p. 447), realizes an irreducible cuspidal
constituent of an admissible representation as both a subrepresentation and
a quotient. Kaplan–Szpruch (2023, p. 4368) give the conclusion for central
extensions. This module isolates an argument for the quotient conclusion
for an ambient representation of finite length. It uses projectivity and
injectivity of the constituent in the category with its central character,
and produces a quotient with that central character by maximizing the
kernel of a surjection.

All representations are objects of `SmoothRep.{0, uG, uV} ℂ G` for a group `G`
with a topology. `χ : Subgroup.center G →* ℂˣ` is arbitrary.
`centralCharacterProperty χ`, `centralDefect χ A z` (the intertwiner
`A z - χ z • id`), `comp_centralDefect`, `centralDefect_eq_zero`,
`hasCentralCharacter_of_centralDefect`, `hom_ext'` and
`projective_and_injective_of_compactRestriction` are from the module
`Langlands.Representation.CompactCoefficient.CentralCharacterProjectivity`.

## Auxiliary lemmas

- `exists_ne_zero_of_isIrreducible`: an irreducible representation has a
  nonzero vector (its module over the group algebra is simple, hence
  nontrivial).
- `hasFiniteLength_of_surjective`, `hasFiniteLength_of_injective`: the target
  of a surjective intertwiner, and the source of an injective intertwiner,
  relate finite length as Mathlib's `IsFiniteLength.of_surjective` and
  `IsFiniteLength.of_injective` do for the associated modules.
- `centralDefect_apply_hom`: pointwise form of `comp_centralDefect`,
  `d_B (f v) = f (d_A v)`.

## Injective central defects

`false_of_injective_centralDefect χ hω hχ hY h z hz`: let `ω` be irreducible
with central character `χ`, `Y` of finite length with `ω` as a subquotient,
and `z` central with `centralDefect χ Y z` injective. Then `False`.

Proof. Write `ω` as a quotient `q : C ↠ ω` of a subrepresentation `i : C ↪ Y`
(`SmoothRep.isSubquotient_iff_exists`). `C` has finite length, hence is
Artinian, and the central defect of `C` is injective (it is the restriction of
that of `Y`, by naturality). An injective endomorphism of an Artinian module is
surjective (`IsArtinian.surjective_of_injective_endomorphism`). Take `w ≠ 0` in
`ω`, `w = q c`, and `c = d_C c'`; then `w = q (d_C c') = d_ω (q c') = 0`
because the central defect of `ω` vanishes (`centralDefect_eq_zero`), a
contradiction.

## Projective and injective objects

`exists_surjective_of_projective_of_injective χ hχ hP hI hY h`: if `⟨ω, hχ⟩`
is projective and injective in the full subcategory
`(centralCharacterProperty χ).FullSubcategory`, and `Y` has central character
`χ` and `ω` as a subquotient, then there is an intertwiner `Y ⟶ ω` with
surjective underlying map.

Proof. With `i : C ↪ Y`, `q : C ↠ ω` as before, `C` has central character `χ`
(it embeds into `Y`), so `i` and `q` are morphisms of the subcategory; `q` is an
epimorphism there because it is surjective. Projectivity splits it:
`s : ω ⟶ C` with `s ≫ q = 𝟙`. Then `j = s ≫ i : ω ⟶ Y` is injective, hence a
monomorphism of the subcategory, and injectivity of `ω` gives `r : Y ⟶ ω` with
`j ≫ r = 𝟙`; `r` is surjective.

## Representations of finite length

`exists_surjective_of_isSubquotient χ hω hχ hext hX h`: let `ω` be irreducible
with central character `χ`, and assume `hext`: every smooth representation
with central character `χ` having `ω` as a subquotient maps onto `ω`. Then
every `X` of finite length (`X.HasFiniteLength`) having `ω` as a subquotient
maps onto `ω`. `X` need not have a central character.

Proof. `X` is Noetherian, so the subrepresentations of `X` satisfy the
ascending chain condition. Among the kernels of surjective intertwiners
`p : X ↠ Y` such that `ω` is a subquotient of `Y` (the identity of `X` is one),
choose a maximal one. Then no surjection `Y ↠ Y'` with nonzero kernel has `ω`
as a subquotient of `Y'` (composing it with `p` would give a strictly larger
kernel). `Y` has finite length.

Fix a central `z` and suppose `d = centralDefect χ Y z` is nonzero, with range
`R`. The quotient map `Y ↠ Y ⧸ R` has the nonzero `d y₀` in its kernel, so `ω`
is not a subquotient of `Y ⧸ R`; by `SmoothRep.irreducibleSubquotient_dichotomy`
it is a subquotient of `R`. The corestriction `d' : Y ↠ R` is surjective, so
its kernel, which is the kernel of `d`, must be zero: `d` is injective,
contradicting `false_of_injective_centralDefect`. Hence every central defect of
`Y` vanishes, `Y` has central character `χ`
(`hasCentralCharacter_of_centralDefect`), and `hext` gives `f : Y ↠ ω`; the
answer is `p ≫ f`.

## Compact restriction

`exists_surjective_of_compactRestriction H χ hχ hω hc hX h` assumes
`[NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]`, an open normal
subgroup `H : OpenSubgroup G` with
`[(H.toSubgroup ⊔ Subgroup.center G).FiniteIndex]`, `ω` irreducible with
central character `χ`, and
`hc : HasCompactSmoothDualCoefficients (SmoothRep.restrictSubgroup H.toSubgroup ω).representation`.
Every `X` of finite length having `ω` as a subquotient then has an intertwiner
`X ⟶ ω` with surjective underlying map.

Proof. `projective_and_injective_of_compactRestriction` makes `⟨ω, hχ⟩`
projective and injective in `M(G)_χ`;
`exists_surjective_of_projective_of_injective` supplies `hext`, and
`exists_surjective_of_isSubquotient` concludes.
