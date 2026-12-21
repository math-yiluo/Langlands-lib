# Restricting the packet assignment by standard degree

The induction of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Hypotheses 1.10.4 and
5.1.1, supplies packet results in specified degree ranges. In the use of
Jacquet modules in §7 it is convenient to have a table whose tempered
occurrences all lie within an upper bound. The following is a formal
restriction of the assignment for that purpose.

`StarBounded.table B N` replaces the occurrences at a key `x` with the
subtype carrying a proof that the standard degree of `x.G` is at most `N`.
The labels and pairings are pulled back along the projection. The group,
parameter and block data are unchanged. `StarBounded.cut N L` carries the
same factor choices, parabolics, normalized intertwining operators and
extensions as `L` on the remaining inducing classes.

`StarBoundedStatement` asserts that every `TableOcc` of the restricted
assignment is in range, and that for each key in range the scalar
intertwining relation `Scalar` for all presentations is equivalent to that
for `L`. The relation includes the splitting, the compatibility of pairings
and the action on every copy of each summand.
