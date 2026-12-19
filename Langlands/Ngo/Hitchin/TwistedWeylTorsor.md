# Simple transitivity after twisting by a line bundle

The pointed cover in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§5.3–5.4, uses regular semisimple toral lifts. The torsor
property of those lifts is needed for the action at the mark and on
the split cameral curve. `TwistedWeylTorsorStatement` isolates its
passage from the toral cover of the outer form to the cover with
coefficients in the line bundle `D`.

Suppose `W.SimplyTransitive` holds on the regular open of `A.cover`.
The conclusion is `SimplyTransitiveOver` for `E.twistedCover D`, the
open `E.twistedRegular D` and the action `W.twistedAction E D`.
Explicitly, given two lifts of the same parameter over any test scheme
whose parameter has image in this open, there is a unique section of
the relative Weyl group carrying the first lift to the second.

In a frame of `D` the cover and regularity condition reduce to the
original ones and the Weyl action is unchanged in coordinates.
Uniqueness of the section makes the local divisions agree on overlaps.
The untwisted input is the conclusion of `ToralTwistTorsorStatement`
under its root datum and characteristic hypotheses. The descent
assertion itself works for a toral twist over a commutative ring.
