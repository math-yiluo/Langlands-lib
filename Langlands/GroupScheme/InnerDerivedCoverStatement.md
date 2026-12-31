# Inner identifications on simply connected derived covers

Let $G,H$ be connected reductive groups over a field $k$ of characteristic
zero. Write $C\to G$ and $C'\to H$ for the simply connected covers of
their derived groups followed by inclusion. Suppose a local isomorphism
$\varphi:G\to H$ over a finite Galois extension $L/k$ changes under each
Galois automorphism by conjugation on the source by a point of $G(L)$.

`Langlands.GroupScheme.InnerDerivedCoverStatement` asserts that, for some
finite Galois extension $E/k$ containing $L$, there is a local isomorphism
$\psi:C\to C'$ over $E$ compatible with $\varphi$ via the two maps to the
ambient groups. Its Galois discrepancies are conjugations by points of
$C(E)$. Both compatibility and the conjugation equations hold on arbitrary
test schemes over the corresponding cover. No cocycle condition on the
chosen conjugating points is asserted.

This internal statement combines functoriality of simply connected covers
under isomorphisms with lifting finitely many conjugations through the
central isogeny to the adjoint quotient. It allows inner comparison of
Levi subgroups to pass to their semisimple factors while keeping track of
the maps used to restrict ambient Killing forms.
