# Changing the elliptic basis

Mœglin–Waldspurger, vol. II, X.5.4, pp. 1209–1211, use the orthogonality
of simple elliptic characters and of the bases obtained by stable transfer.
`OrthogonalStatement` treats the corresponding linear algebra in a complex
inner product space $E$. The bases $P,Q$ are algebraic and orthogonal.
They need not be normalized. A test $f$ gives a linear functional $L_f$
on $E$, for example by evaluating an induced character on $f$. Thus the
two families on the tests are $L_f(P_i)$ and $L_f(Q_j)$.

The ordinary change of coordinates gives the finite trace identities. Suppose
that indices carry labels, for instance Levi spaces with central characters,
and vectors with different labels pair to zero. For every type and every
fixed label, finiteness of the set of visible basis vectors is equivalent in
the two bases. This is the elementary orthogonal change used on p. 1211.
It applies even when the sets of basis vectors for the label are infinite.

The last part supplies a uniform criterion for applying `TraceBasis.ChangeStatement`
when labels vary. The intended action of $\Gamma$ is by unramified twists.
Assume the following properties of the choice of bases and tests.

* Simultaneous twisting preserves the vanishing of cross pairings.
* Each orbit in either basis is visible throughout at some common type.
* Only finitely many orbits of the first basis are visible at any fixed type.

Then the last property holds for the second basis as well. Both orbit
partitions satisfy `Blocks` and in both directions each output orbit
receives contributions from finitely many input orbits. The orbit hypotheses
are additional representation-theoretic inputs for this uniform conclusion.
The fixed-label assertion is independent of them.
