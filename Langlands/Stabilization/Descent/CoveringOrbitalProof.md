# From matching coefficients to stable orbital integrals

`coveringOrbital` proves [CoveringOrbitalStatement](CoveringOrbital.md).
It gives the local hypothesis `Factors.Orbital` of
[NonstandardProductTransfer](NonstandardProductTransfer.md). The input
consists of `CoveringExpansionStatement`, `DescentGermStatement` and,
at each place, a diagram satisfying `Expansion`, `Covers` and `TestsMatch`.

Fix a place \(a\), an auxiliary quotient class \(z\) and a test \(x\)
representing it. Write \(e\) for the bijection from diagram branches to
chosen representatives. For each diagram branch \(b\), apply
[`Matching.composite_exists`](../../Endoscopy/SimultaneousTransfer/CompositeRows.md)
to the descended test \(\mathrm{down}_b x\). The two transfer existence
hypotheses give a test \(g_b\) matching every regular row of the composite.
Put \(f_y=g_{e^{-1}(y)}\). The first clause of `TestsMatch` identifies
the class of \(f_{e(b)}=g_b\) modulo the stable germ kernel with the
branch transfer of \(z\). This fixes every \(f_y\) independently of the
row and of the small parameter.

Apply [CoveringExpansionStatement](CoveringExpansion.md) with the supplied
factor laws, vanishing perturbations, scalars, orbital descent, argument
control and coordinate expansions. Use its row formula on \(x\). On a
common set in the diagram filter the parent and child indices agree, the
direct row evaluates the second test, and the row formula holds. At the
common index \(j\), each local summand evaluates \(g_b\) by its composite
matching equation. Reindex by \(e\) using `Fintype.sum_equiv`. The scalar
condition gives the identity called `weightedAt` in the proof,
\[
 SO_{R,j}(N.\mathrm{second}_a(z))
   = \sum_y n_a(y)^{-1}\delta_a(y)\,SO_{L,j}(f_y).
\]
Here \(SO_{L,j}\) and \(SO_{R,j}\) are the two measured orbital forms,
and \(n_a(y)\) is the supplied local component index.

Apply `Covers` to the set of diagram indices satisfying this identity
at the child row. For every sufficiently small parameter \(c\), every
measured row at \(c\) lifts to that set. Intersect this neighborhood
with the one in `MatchesNear` from the last clause of `TestsMatch`.
On each such row the first test has the same orbital evaluation as the
second, so both equal the displayed sum. This single neighborhood works
for all rows, though it may depend on \(a\) and \(z\).

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.9, pp. 831–832, use this local calculation before taking
the product over places. The coefficient combines the inverse component
index with the transfer constant of VII.5.7, p. 826. The diagram supplies
the matching and normalization data, including the compatibility needed
for the measured expansions. The conclusion concerns stable orbital
germs near zero.
