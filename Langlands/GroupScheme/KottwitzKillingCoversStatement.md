# Factor comparisons on simply connected inner forms

`KottwitzKillingCoversStatement` isolates a local input to the comparison
of Killing forms. Let $K$ be a nonarchimedean local field of characteristic
zero and $L/K$ a finite Galois extension. The affine groups $A,B$ are
simply connected, $A$ is quasi-split and $B$ is anisotropic. They map by
$f,g$ into affine connected reductive groups $G,H$, with injective
differentials. Local isomorphisms $\varphi:G\to H$ and $\psi:A\to B$ over
$L$ give a commutative square on all test schemes over the cover. For
each Galois automorphism the translated $\psi$ is obtained by precomposing
with conjugation by an $L$-point of $A$.

The conclusion asks for presentations of $A,B$ as products of affine
factors $C_t,D_t$ on the same finite index type and natural numbers $r(t)$
whose sum is the split rank of $A$. On each pair, the ambient Killing
self-pairings pulled back by the coordinate inclusions, presentations and
$f,g$ must admit a `KottwitzHilbert.TraceDecomposition` of index $r(t)$.
The forms used here are those of $G,H$. The product presentations need
not satisfy a prescribed compatibility with $\psi$.

This internal statement is motivated by the description of anisotropic
simply connected almost-simple factors by restriction of scalars of
division algebra norm-one groups in `LocalAnisotropicLieStatement`.
The expected pair on the quasi-split side is the corresponding restricted
special linear group, with split rank the reduced degree minus one.
`KottwitzKillingDivisionStatement` describes the trace comparison for
such a pair given compatible identifications of its Lie algebras.

`KottwitzKillingCoversReductionStatement` asserts that this input implies
`KottwitzKillingDecompositionStatement`. The intended application takes
the simply connected covers of the derived groups of corresponding
cocharacter centralizers, using `InnerCocharacterTransferStatement`,
`InnerCentralizerCenterStatement` and `InnerDerivedCoverStatement`.
On the original side the cocharacter has the same centralizer as
a maximal split torus. This puts the torus in the center
of that centralizer, leaving rank zero for its derived cover by
`SplitCentralizerRankStatement` and `DerivedCoverRankStatement`.
The common center cancels in the rank difference, and
`KottwitzKillingCentralizersStatement` combines the factor comparisons.
