# Elementary implications for represented cuspidal association

This module proves the elementary implications among the four conditions
of the Theorem of Renard VI.5.4. It proves none of the propositions of
VI.5.2–VI.5.4 by itself. Its general smooth-representation arguments retain
the actual subquotient relation `SmoothRep.IsSubquotient`.

`exists_common_irreducible_subquotient_of_nonzeroHom` takes a smooth
morphism with a vector having nonzero image. Its actual invariant image is
nonzero, is a quotient of the source, and embeds in the target. The
published complex smooth irreducible-subquotient existence theorem gives
an irreducible actual subquotient of that image; published transitivity
makes it a subquotient of each ambient object. Finite length is not needed.
This is the image argument of
`SmoothRep.irreducibleSubquotientProperties_offDiagonalHomsZero`, with the
common constituent kept as an existential witness.

`exists_common_irreducible_subquotient_of_sameFactors` applies the
published `sameFactorsCommonSubquotient` theorem to a nonzero source with
matching Jordan–Hölder factors. It bundles the first concrete subquotient
as the common smooth object and turns the supplied representation
equivalence into a smooth isomorphism to the second concrete subquotient.
Nonzeroness excludes the empty composition series.

`association_tfae_of_implications` assembles the exact ordered four
conditions from three explicit substantive implications: association to
nonzero Hom, association to equal Jordan–Hölder factors, and common
irreducible subquotient to association. The two preceding lemmas provide
the other arrows. The association proposition is a parameter; those
three implications are hypotheses and are not established here.
All ambient smooth objects have complex coefficients, the same group,
and the same carrier universe, as do the two induced objects and the
common constituent in the represented target.

The mathematical provenance is the elementary part of the proof of
Renard, *Représentations des groupes réductifs p-adiques*, 9 July 2026,
VI.5.4 Theorem, printed pp.173–175 / PDF pp.179–181. Registered source:
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
The implemented route uses published actual smooth image, transitivity,
existence and factor-matching lemmas; it makes no structural claim about
actual parabolics or cuspidal data.
