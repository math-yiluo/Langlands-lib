# Integral coroot bases adapted to a face

This module derives a lattice input for the centre comparison in
C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 17.18, pp. 180–181. The construction works on a
reflection subsystem, so the chosen positive system need only be stable
there.

`CorootChamber ρ S R` consists of a stable reflection subsystem `R`, a
subset `S` and two integral forms `f` and `p` on the cocharacter lattice.
The first is regular on the coroots of `R` and its positive system is
stable under `ρ`. The second is nonnegative on those positive coroots and
cuts out `S` by vanishing within `R`.

`simple` indexes the indecomposable positive coroots. The action preserves
indecomposability since it permutes the positive coroots and preserves
addition in both directions. `independent` applies linear independence of
the simple roots to the flipped restricted datum. For `span_face`, write
each coroot up to sign as a sum of positive simple coroots. If the sum
lies on a face, nonnegativity forces every summand to lie on that face.
Induction in the additive monoid closure therefore gives integral spanning
on any such face. The zero form gives `span_full` and the specified form
`p` gives `span_base`.

`adapted` transports these results along an enumeration of the simple
coroots. `exists_adapted` uses a finite ordinal to give `AdaptedCoroots`
in the small index universe even when the original root index type lives
in a larger universe.
