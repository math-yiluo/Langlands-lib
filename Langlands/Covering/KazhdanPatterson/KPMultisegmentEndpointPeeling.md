# Selecting and removing an extreme endpoint

In a nonempty enumeration of cuspidal segments, choose a first member
with maximal scalar norm, using a scalar of absolute value less than one.
Scalar norms strictly decrease along each segment. Equality of weak
classes gives equality of scalar norms, so the chosen weak class occurs
only at first members. A last member of minimal scalar norm gives the
corresponding result for last members.

For either endpoint, the shortest segment with the specified weak class
is obtained by minimizing length among the matching positions. If that
segment has at least two members, split it into its endpoint singleton
and its nonempty remainder. Their degrees add up to the original degree,
and the weak class of the removed member is absent from the remainder
because distinct positions have distinct weak classes.

The permutation lemma moves the selected segment to the front of the
list, retaining every other occurrence. Weak linkage is symmetric under
uniqueness of the positive reducibility exponent, by negating the
coordinate shift in its interval description. Thus pairwise weak
unlinking persists under the permutation and holds on its tail. The
shortest-endpoint truncation criterion gives weak unlinking of the
remainder with each untouched segment.

This is the interval selection used to collect an endpoint class in the
unlinked-product argument of Kaplan, Lapid, and Zou, proof of
Theorem 7.5, p. 1084. The finite minimization and the residual list
construction are derived consequences of the endpoint norm and
truncation lemmas.
