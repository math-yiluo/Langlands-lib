# Noncentral principal germs from regular stable coverage

In *A stable trace formula III. Proof of the main theorems*, §3,
pp. 35–36, Arthur eliminates the noncentral principal contribution
in (3.5) by descent and stability. Here the descent identity need
only hold on the image of a centralizer slice. We transfer its
stability conclusion to the common regular rows used in (3.7).

## Regular coverage

Write \(D,A\) for the Levi and centralizer germ centres, \(L,N\)
for their embeddings into the two ambient groups, and \(P\) for the
stable input slice. `ReflectsRegular` says that, over a neighbourhood
of the parameter of \(A\), a slice point lying over a common regular
row for \(L\) is common regular for \(N\).
`RegularStablePatch.reflects` obtains this from a regular patch.

Suppose \(P\) covers the regular stable rows and \(c\) realizes
descent. If all sufficiently near common regular stable rows downstairs
belong to a submodule \(H\), `stable_cover_mem` places the upstairs
rows in \(c^\vee H\) eventually. Intersect the neighbourhood for
membership in \(H\) with the neighbourhood of regularity reflection.
Coverage there supplies a slice point \(p\) and a unit \(u\) relating
the stable rows. Zero rows lift to zero. For a nonzero row the clopen
cut argument of `RegularStablePatch.index_eq` identifies the two
parameters. Hence the ambient row at \(p\) has the same common
regularity, which reflects to \(p\). Scaling its lower row by
\(u/P.\mathrm{weight}(p)\) gives the desired lift.

`tendsto_stable_cover` applies this to intersections of the lower
stable equisingular support with distributions supported over a
neighbourhood of \(A\). By `tendsto_sourceStableRow` these submodules
eventually contain the lower common regular rows. Their images give
the required convergence to the image filter. Each neighbourhood can
use different lifts, so the argument requires neither a compact patch
nor isolation of the central parameter. It does not assert surjectivity
on the full equisingular filter.

## Principal expansion and top term

`PrincipalGermRows.of_cover` pulls eventual stable output on the slice
back along this convergence. The stable part of the output lies in
the stable dual, as required for the regular top constraint.

`PrincipalGermRows.of_noncentral` uses one raw expansion and the same
target top maps in the descent and expansion calculations.
`InvariantGermRecursionStatement` converts the raw expansion using
lower recursion and the identification of proper terms.
`StableGermExpansionStatement` then gives the principal expansion from
the comparisons on smaller indices, target charts and proper germ
fibres. In the equal split case the lower chart takes the identity to
the identity, which gives containment of the two lower centres by
`slice_contains_iff`. Prior integral stability and prior developments
give the selected lower germ stable values by
`prior_stable_germs_of_stability`. With the elliptic descent data,
`NoncentralStableGermDescent` now gives stable output on the slice for
the very top map of the expansion. This supplies `of_cover`.

These three independent statements and `RegularEquisingularStatement`
are hypotheses. Coverage, regularity reflection, the raw and lower
data and the indicated induction hypotheses are also inputs. The
resulting rows can be used in `PrincipalGermRows.shalika` on unstable
tests with the parabolic vanishing condition.
