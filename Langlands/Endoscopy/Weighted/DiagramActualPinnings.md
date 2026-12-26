# Coordinates on the actual diagram centralizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, uses the torus of the endoscopic centralizer and the
neutral fixed torus on the original side. The comparison of the original
connected centralizer with the barred group involves a choice of geometric
isomorphism. The construction here treats the case in which the two outer
groups used to describe the Lie diagram are the connected centralizers
themselves.

Let `Q` be an unramified diagram and `V` a `DiagramOriginalDirection`
at the corresponding centralizer point `P`. The two tori are maximal
as in [DiagramCentralizerPinnings](DiagramCentralizerPinnings.md).
`sourcePinned` equips `Q.pair.E` with the torus `Q.pair.B`,
and `targetPinned` equips `P.D` with the torus `Q.torus.W` included
by `Q.torus.a ≫ V.i`. On each side we allow any prescribed base of
the root datum and choose root vectors for that base by `rebase`.

Given the cocharacter coordinates of the original reference torus
and their compatibility with the twist, `actualReference` takes the
endoscopic coordinates to be pushforward along `Q.pair.d`. Its inverse
comes from the inverse torus isomorphism. In `actualReference_endoscopic`
the inverse cancels this pushforward, so the endoscopic comparison
on cocharacters is the identity.

For Lie data using these pinnings, `actualCentralizers` constructs
`CentralizerData` from two equalities on cocharacters. The first is
the preceding identity for `actualReference`. The second says that
the map on the fixed side, obtained from the torus inclusion and the
diagram conjugation, agrees with `L.C.g`. This second equality and
the Lie data remain hypotheses. Both root datum equivalences are the
identity. Their actions on the chosen bases leave the supports of
simple roots unchanged. Since a base is determined by its support,
the two rebased pinnings on each side have the same star action.
This verifies both Galois comparisons without an additional hypothesis
on them.
