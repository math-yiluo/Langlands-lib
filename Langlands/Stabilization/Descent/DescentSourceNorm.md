# The simultaneous kernel of the source orbit norms

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, p. 381, proof of (4), use the simple roots of the
adjoint torus to pass from the equations \(N\alpha(t)=1\) to
\(t\in Z(G)(1-\theta)T\). The equality argument on p. 382 uses the
adjoint parameter of III.6.1, p. 377. The orbit sum and the signed
centralizer test are given in vol. 2, VII.1.1, p. 749.

`DescentSourceNormStatement` isolates the geometric calculation on the
source of any `MW.Frame` over a number field \(F\). All points in the
statement are over \(\overline F\). The quotient map `A.T.conorm` is
\(T\to T/(1-\theta)T\). For an absolute root `a` with its descended
orbit sums, the character `a.normRoot` pulls back to the sum over the
orbit of \(\alpha\). The twist on characters acts by pullback along
\(\theta^{-1}\). Thus the first assertion reads
\[
  (N\alpha)(t)=\prod_{j=0}^{d_\alpha-1}\alpha(\theta^{-j}t),
  \qquad d_\alpha=|\langle\theta\rangle\alpha|.
\]
A fixed root contributes one factor. In particular there is no extra
power from the stabilizer of the root. The scale in `OrbitRoot.endoPair`
belongs to the endoscopic root and does not enter this product.

The second assertion identifies the common kernel over **all** absolute
roots with the set of \(z\,y/\theta(y)\), where `centre A` is the
preimage of the geometric centre under the inclusion of the framed
torus. To see the origin of the criterion, take a twist-stable simple
system. Its characters give independent coordinates on the adjoint
torus. A tuple with product one around each simple cycle is a quotient
of a tuple by its twist, by successive multiplication around the cycle.
Lift this tuple through the map to the adjoint torus over the algebraic
closure. The residual factor is central. Conversely every root vanishes
multiplicatively on the centre and the orbit products telescope on
\(y/\theta(y)\).

This criterion applies for every root type. Deducing its equations from
a full subsystem in the particular case is a separate step. The signed
test alone would give \(-1\) for a root of type 3. The criterion gives
neither rational lifts of \(z,y\) nor a rational representative of a
stable parameter.
