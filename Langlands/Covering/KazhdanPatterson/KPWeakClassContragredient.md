# Smooth duals of weak classes

A weak class (`KPWeakClass`) is a size \(s\) together with a class of irreducible
genuine representations of the cover of \(\mathrm{GL}_s(F)\) up to weak
equivalence (Kaplan, Lapid and Zou, Definition 4.2): up to the twist by
\(\chi\circ\det\) for a character \(\chi\) of \(F^\times\) with \(\chi^n=1\). This
module defines the dual of a weak class and computes the
words of dual segments and of dual enumerations.

## Duality on weak classes

- `isKPWeaklyEquivalent_of_objIso`: weak equivalence of genuine representations
  depends only on the underlying smooth representations. Isomorphic underlying
  representations may be genuine for different coefficient characters.
- `kpGenuine_isAdmissible_of_isIrreducible'`: an irreducible genuine
  representation of the cover of \(\mathrm{GL}_s(F)\) is admissible. The proof
  transports it to the whole standard Levi subgroup and applies
  `kpStandardLevi_isAdmissible_of_isIrreducible`.
- `kpGenuine_contragredient_isIrreducible`: its smooth dual, genuine for the
  inverse coefficient character, is irreducible. This uses
  `SmoothRep.isIrreducible_contragredient_iff` for admissible representations.
- `KPWeakClass.contragredient` sends a weak class for `ε` to the weak class, for
  `ε.inverse`, of the smooth dual of a chosen representative.
  `KPWeakClass.contragredient_kpWeakClassOf` shows that the class of the dual of
  any representative is the same, because duality preserves weak equivalence.
- `KPWeakClass.contragredient_injective`: if the duals of two classes are weakly
  equivalent, so are the biduals, and the biduals of admissible representations
  are isomorphic to the representations (`SmoothRep.bidualIso`). Hence duality on
  weak classes is injective.

## Words of dual segments

The dual of the segment \([a,b]_\rho\) is \([-b,-a]_{\rho^\vee}\), so its member at
index \(i\) is the dual of the original member at the reversed index.
`KPCuspidalSegment.contragredient_memberWeakClass_rev` records this for member
weak classes, using `KPSegment.memberContragredientIso`. Consequently:

- `KPCuspidalSegment.weakWord_contragredient`: the word of the dual segment is
  the reverse of the image of the word under `KPWeakClass.contragredient`;
- `KPCuspidalSegment.weakWordDown_eq_reverse`: the decreasing word is the
  reversed word;
- `KPCuspidalSegment.weakWordDown_contragredient`: the same formula as for the
  word holds for the decreasing word.

For an enumeration `d`, `contragredient` dualizes each segment in place and
`contragredientReverse` also reverses the order of the segments.

- `KPMultisegmentOrdering.segmentWords_contragredient` and
  `headSegmentWords_contragredient` apply the segment formulas position by
  position.
- `segmentWords_contragredientReverse` and `headSegmentWords_contragredientReverse`
  identify the word lists of the reversed dual enumeration with the reversed word
  lists of the pointwise dual. `ofFn_rev` is the list identity used here.
- `headSegmentWords_eq_map_reverse` writes the decreasing words of `d` as the
  reversed segment words.

Weak equivalence is Definition 4.2 (§4.1, pp. 1061–1063), the duality of segments
is Proposition 7.2, and the dual multisegment is defined before Theorem 7.5
(pp. 1082–1084) in Kaplan, Lapid and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
