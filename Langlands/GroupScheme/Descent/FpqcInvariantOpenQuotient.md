# Quotients of invariant opens

`InvariantOpenQuotient` records an invariant open of a group-scheme Čech datum,
its quotient scheme over the base, and the cartesian square and relation
identity. `ofIsQuasiAffine` obtains this data from quasi-affine descent.

If two test morphisms into an invariant open have the same quotient image, they
lie over the same base point. The datum transports the first morphism to the
base coordinate of the second. Invariance places the transported morphism back
in the open. The cartesian quotient square identifies it with the second
morphism because their base coordinates and their quotient images agree.

The projection is a base change of the covering morphism. For an fpqc cover
it is an effective epimorphism, so the map induced by an inclusion of
invariant opens descends to their quotients. Pasting the cartesian quotient
squares shows that base change recovers the inclusion. Open immersion descends
along the same fpqc projection. The projection formula gives functoriality.

Restricting a quotient to an open downstairs gives a quotient of its inverse
image upstairs. The source and target projections give cartesian squares
with the invariant open. The relation equation on those restricted
projections makes their inverse images of the chosen downstairs open
agree. The restricted map to the quotient is cartesian by pasting, and
the quotient equation follows by composing with the downstairs open
immersion and using its monomorphism property.

These are the transition maps for the local gluing step in effective descent
from invariant quasi-affine opens. The construction combines the cartesian
quotient in Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.1
Theorem 6(b), printed p. 136, with morphism descent in Theorem 6(a),
printed pp. 135–136. The latter step uses Mathlib's fpqc effective epimorphisms.
The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the
retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
