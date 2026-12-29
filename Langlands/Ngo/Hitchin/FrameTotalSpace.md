# Total spaces of frames and changes of test

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), presents the Picard stack by changing
frames. Here we derive the scheme maps needed to compare that presentation
on varying test schemes. Fix a field-valued parameter, smooth coefficients
and a `RigidifiedRepresentation` of the framed classes.

For a Picard object $Q$ over $T$, `frameTotal` is its frame torsor
viewed as an object over $T$ in the category of tests over the parameter
field. Its identity defines `totalLift`. Restriction of this lift gives
`totalFrameEquiv` between maps to the total space and lifts of $Q$.
Indeed every object of the iterated slice can be written using a scheme
over the underlying scheme of $T$, where the result follows from the
representing equivalence `frameRep`.

For $f:S\to T$, `frameTransfer` is the map from the total space of frames
of $f^*Q$ to that of $Q$ over $f$. It represents the transfer of the
universal lift, hence it acts by transfer on every point. Likewise the
map `totalMap` induced by a Picard arrow acts by postcomposition of the
identifying isomorphism of each lift.

Evaluating on the universal lift proves three equations of scheme maps.
Transfer commutes with Picard arrows. For an identity it is the map
induced by the unit comparison. For $g:R\to S$, transfer along $fg$
first applies the map induced by $(fg)^*Q\simeq g^*f^*Q$, then transfers
along $g$ and along $f$. These are equations on total spaces before
packing the maps as isomorphisms of torsors with equivariant maps.
