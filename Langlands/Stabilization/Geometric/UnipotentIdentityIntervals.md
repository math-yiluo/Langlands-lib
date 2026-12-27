# Ordinary interval integrals at the identity parts

The construction combines the Hecke unit and change of places in James
Arthur, *A stable trace formula I*, §§1–2, pp. 13–15 and 30–34, with the
unipotent comparison in *A stable trace formula III*, §9, pp. 128–131.
It gives a sufficient set of ordinary integral data for one step of the
return from the enlarged set of places.

`RawFamilies.identityPairs` uses the selected raw series in the ambient
case and each proper Levi, both before and after enlargement. All extra
scales in the restriction are one. The enlarged cases belong to the
resolved system by their identity bases. This use of the bases imposes
no projection requirement on general elliptic products.

`IdentityInterval` specifies the interval integrals for those pairs,
the two expansions on sections of a common distribution, and the
strict splitting on orbital basis elements. The chosen tests on the new
places are the explicit central-character units. The character is trivial
on bounded central elements outside the original places. On a translate
of the integral box by a central element the unit transforms by the
inverse character.

`level` selects the identity parts by the induction statement.
`spherical` checks the ambient unit when the raw levels agree with the
integral levels. `laws` uses this agreement for each proper Levi, rewriting
the chosen small series level to its raw level. The section laws then
supply the nonzero evaluations from conjugacy measures, local finiteness
and the Hecke realization, equate the two distribution expansions, and
convert basis splitting to matrix splitting.

`inputs` applies `IntervalIntegrals.ordinary` using the original radical
measures and semisimple support. The raw source selection supplies every
invariant projection required by `LeviData.integralTests`, by cases on
the Levi index. `LeviData.identityInputs` completes the construction at
an enlarged set containing a finite place. This is conditional on the
specified interval data, the identity bases, the Hecke realization and
the stated local and projection results. The proof of `inputs` only
needs level agreement on the proper Levis. The ambient spherical formula
is available separately for comparison with auxiliary groups.
