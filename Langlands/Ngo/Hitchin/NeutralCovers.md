# Simultaneous choices on finite étale covers

For the component choices in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 4.10.2, `choices` starts with any finite family of surjective
finite étale maps to a scheme $S$. It constructs a finite nonempty list of
surjective finite étale covers, each with a map to every member of the
family over $S$. Every system of choices over a nonempty one-point test
scheme factors through one of these covers.

First take successive fibre products by induction on the finite index type,
using the identity cover for the empty family. The resulting single cover
suffices if $S$ is disconnected.

For connected $S$ choose a point $s$. Every nonempty clopen part of the
product maps onto $S$, since the finite étale map is closed and open. Hence
each such part meets the finite fibre over $s$. Split any disconnected
clopen into two nonempty disjoint clopens. The number of points in that
fibre strictly decreases in both parts, so strong induction gives a finite
covering by connected clopen parts. Restriction to each part is still
finite étale and surjective. A map from a nonempty one-point test scheme
lands in a single part and factors through its open immersion.
