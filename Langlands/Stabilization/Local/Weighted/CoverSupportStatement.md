# Finite orbit support in a covering chart

`CoverSupportLaws` isolates the rational conjugacy argument for the dual
maps and the finite central decomposition in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.3.1,
p. 346. The neighborhood and the test maps are on p. 344. The finite
quotient is by the full image of \(G^\flat(F)\) as on pp. 345–346.

Here `FiniteOrbits` means containment in finitely many rational
conjugacy classes. For a set \(A\) in the star neighborhood,
`projected` takes the union of the target conjugacy classes meeting
\(q(A)\). If \(A\) has finite orbit support then this union still has
finite orbit support and lies in \(q(V^\star)\).

Conversely, let \(O\) have finite orbit support in the target. Assume
the star neighborhood is invariant under star conjugation and a finite
system of representatives for the full image exists. Among all
\(zq(x)\in O\) with \(x\in V^\star\), only finitely many \(z\) occur,
and the set of \(x\) is contained in finitely many star conjugacy
classes. These are `centers O` and `starPart O`, respectively. The
assertions include singular points. No Haar measure factors enter
these bounds on the carrying sets.
