# Virtual Frobenius and pulled-back away levels

The level relation in Kottwitz's construction of the Frobenius endomorphism of a
virtual abelian variety gives the orbit equation used here. The construction
below also applies to a pair of away levels on the representative tuple at a
common refinement. See Kottwitz, *Points on Some Shimura Varieties over Finite
Fields*, JAMS 5 (1992), §16, pp. 429–430.

At the identity geometric point of the residue closure, relative Frobenius
maps an orbit to its pullback orbit. The Lean proof uses the Tate base change
formula for relative Frobenius and identifies the pullback along absolute
Frobenius with transport along the induced finite étale path. Composing with
the rational Tate map of the fixed tuple isomorphism gives
`FixedTuple.traitFrobenius_orbit_pullback`.

Given that virtual Frobenius carries the first orbit to the second at the
identity point, `FixedTuple.traitFrobeniusLevelIso` equips the tuple
isomorphism with level compatibility from the pullback of the first level to
the second. Finite étale paths connect the identity point to each geometric
point of the residue closure. Naturality of the rational Tate map of the
tuple isomorphism transports the identity-point equation along those paths.
