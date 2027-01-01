# Central heights and the finite group of twists fixing a character

`CentralPeriods.Statement` derives two lattice conditions for the
central character argument of Mœglin–Waldspurger II, X.3.3, p. 1161,
formula (1) and its following remark. The input `CentreHeights.Statement`
is the finite-height assertion used also for X.7.2, p. 1228 and X.7.3,
p. 1233.

Let the field be nonarchimedean local of characteristic zero. Fix a
source space, a local triplet and an `EllipticPairing.Family` \(S\).
Only its ambient fixed split component \(A\) enters the construction.
Choose an additive isomorphism \(e\) from the height image to a full
lattice \(\Lambda\) in a real vector space \(E\). Let \(H(z)\) denote
the linear height in these coordinates of the image of \(z\in A(F)\).

Assuming `CentreHeights.Statement`, there is a finite real basis of
\(E\) such that a vector of \(\Lambda\) belongs to \(H(A(F))\) if and
only if every coordinate is an integer. This is `EllipticMatrix.centralLattice`.
There is also a finite subgroup \(K\) of the ambient imaginary twist
torus given by
\[
 k\in K\quad\Longleftrightarrow\quad
 \exp(i\langle k,H(z)\rangle)=1 \quad\text{for all }z\in A(F).
\]
The phase convention uses periods \(2\pi\mathbb Z\). Such twists leave
any fixed scalar central character unchanged. No choice of a basis of
elliptic traces or action matrices on that basis is asserted.
