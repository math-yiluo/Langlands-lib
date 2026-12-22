# Root coordinates on induced Levi cuts

The splitting in Halleck-Dubé, arXiv:2611.26750v1, Lemma 16.14 (p. 154),
involves the induced groups of Definition 14.18 (pp. 127–128).
This module works out the coordinate changes for an `InducedDatum` on
a subsystem $R$ of the common root system. They apply in a proper Levi
as well as in the ambient group.

`pullRoots` takes the inverse image under the root indexing map into the
ambient system. `pushRoots` takes the direct image, so pulling back and
then pushing forward intersects a set with $R$. An invariant integral cut
for the twisted action pulls back to an invariant integral cut. If
$R\cap M=S$, the original cut at $M$ is invariant under the twist, and
its restriction cuts out the induced base Levi. The chamber hypothesis
on $S$ supplies the regular direction there. These are the two parts of
`directions`.

`flat_push` and `flat_pull` are equalities inside a single real space.
They follow by evaluating the pulled back frame on each root and
intertwining the two rational actions on characters by tensor induction.
`invariant` carries an invariant frame for the twisted action to an
invariant frame for the induced system. As in `PairedInvariantFrameProof`,
the root and coroot identities intertwine each reflection with its
ambient reflection. Closure induction gives the same conclusion for
Weyl transformations. The character isomorphism conjugates these actions
and the Galois actions in real coordinates, preserving the norm identities.
