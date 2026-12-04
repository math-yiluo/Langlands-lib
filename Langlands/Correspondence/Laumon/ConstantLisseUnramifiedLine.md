# Lisse lines on the constants and unramified characters of the completed end

## Statement

`ConstantLisseUnramifiedLineStatement` concerns a finite field `k`, a
prime `ℓ` and an arithmetic lisse sheaf `U` on `Spec k` whose
monodromy representation of the Galois group of `endConstants k` over
`k` has `Module.finrank` one over `PadicAlgCl ℓ`. It asserts that there
is an unramified `ℓ`-adic character `χ` of the absolute Galois group of
`LaurentSeries k` such that `U` is isomorphic to `unramifiedLine k ℓ χ`.
`constantLisseUnramifiedLine` proves it.

This is a derived comparison: every rank-one arithmetic lisse sheaf on
the finite constants is realized as a line `unramifiedLine`, defined
through a character of the completed end that is trivial on inertia.
The Galois group of the constants is the quotient of the local Galois
group by inertia (Laumon (1987), (2.1.1), printed p. 151), and the
characters used are those trivial on inertia, the unramified condition
of (2.1.5), printed p. 154. The comparison is used for the lines
from the constants that appear after the change of constants of
(2.5.2), printed p. 165.

## Supporting results

- `exists_scalarCharacter_finiteValues`: a continuous rank-one
  representation over `PadicAlgCl ℓ` that is defined over a finite
  extension of `ℚ_ℓ` acts through a continuous character `δ` with
  values in units, and all values `δ g` lie in one finite intermediate
  extension `L`.
- `representation_eq_smul_of_equiv_restrict`: let `A` be a
  representation of `G`, let `B` be equivalent to the restriction of
  `A` along `q : G' → G`, and let `p : H → G'` be such that `q ∘ p` is
  surjective. If `B` acts at `p h` through the scalar `χ h` and
  `χ h = δ (q (p h))`, then `A` acts at every `g` through the scalar
  `δ g`.
- `unramifiedLineConstantsEquiv`: the equivalence, given by
  `fieldMonodromyEquivRestrict`, between the monodromy of
  `unramifiedLine k ℓ χ` on the constants, restricted along
  `constantsGalois k`, and the monodromy of its pullback along
  `puncturedEndToBase k .zero`.
- `finrank_unramifiedLine_constants`: the monodromy of
  `unramifiedLine k ℓ χ` on the constants has rank one.
- `exists_constantsGalois_completionRestriction_eq`: the composite of
  `completionRestriction k` and `constantsGalois k` is surjective.
- `unramifiedLine_constants_monodromy`: if `χ σ` equals
  `δ (constantsGalois k (completionRestriction k σ))` for all `σ`, then
  the Galois group of the constants acts on `unramifiedLine k ℓ χ`
  through `δ`, and this line has rank one.
- `exists_unramifiedLine_iso_of_constant_rank_one`: the statement for a
  fixed `k` and `ℓ`.

## Proof

For `exists_scalarCharacter_finiteValues`, the character comes from
`exists_continuous_scalarCharacter`. In the basis that
`IsLadicDefinedOverFiniteExtension` provides, the only matrix entry is
`δ g`, so `δ g` lies in the finite extension of that model.

`representation_eq_smul_of_equiv_restrict` writes `g = q (p h)` and
applies the injective linear equivalence. The intertwining relation
turns the action of `g` into the action of `p h` on `B`, which is
multiplication by `χ h = δ g`.

The rank of `unramifiedLine k ℓ χ` on the constants equals the rank of
its pullback to the end at `0` through `unramifiedLineConstantsEquiv`.
That rank equals the rank on the completed end by
`rank_endCompletionLisseFunctor_obj`, and the rank on the completed end
is one by `completedUnramifiedLine_rank_monodromy`. Surjectivity onto
the constants Galois group combines `constantsGalois_surjective` with
the bijectivity of `completionRestriction k`
(`henselianCompletionGalois`). By `unramifiedLineMonodromy`, an element
`σ` acts on the pullback to the end at `0` through `χ σ`.
`representation_eq_smul_of_equiv_restrict` then gives
`unramifiedLine_constants_monodromy`.

For the main result, `exists_scalarCharacter_finiteValues` gives the
character `δ` of `U`. Continuity comes from
`isLadicContinuous_fieldMonodromyRepresentation`, and the finite model
from `isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation`.
Let `p` be `constantsGalois k` composed with `completionRestriction k`.
It is continuous by `continuous_constantsGalois` and the continuity of
`completionRestriction k`. By `mem_absoluteInertia_iff`, it is trivial
on absolute inertia. Hence `δ ∘ p` is a continuous unramified character
with values in `L`, an element of `ladicUnramifiedCharacters`. By
`unramifiedLine_constants_monodromy`, the line of this character has
rank one and the same scalar action `δ` on the constants as `U`.
`exists_lisseIso_of_rank_scalar` lifts this to an isomorphism of lisse
sheaves, using full faithfulness of field monodromy, which holds
because `fieldGaloisToAut` is surjective.
