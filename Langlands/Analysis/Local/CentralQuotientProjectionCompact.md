# Compact preimages in a projection from the central quotient

Let \(G\) be a locally compact topological group and \(H\subset G\) a
closed subgroup containing the group center \(Z\). If the left quotient
of \(H\) by its copy of \(Z\) is compact, then
`centralQuotientProjectionCompact` proves that the inverse image of
each compact subset of \(H\backslash G\) in \(G/Z\) is compact.

Lift the compact set to a compact set in \(G\) by the compact lifting
lemma for left quotients. Each group representative over the compact
set differs from a point of the lift by left multiplication by an
element of \(H\). In \(G/Z\) the image of \(H\) is compact, as it is
a continuous image of the compact relative quotient. The inverse image
is a closed subset of the product of these two compact images.

Consequently the pushforward of a Borel measure finite on compact
sets of \(G/Z\) is finite on compact sets of \(H\backslash G\).
This gives the compact finiteness needed for elliptic orbital bounds
used in the full-center form of Harish-Chandra's Lemma 1.15 in
*Admissible invariant distributions on reductive p-adic groups* (1999),
§1.5, printed p. 11.
