# Proof of the invariant spectral neighborhood criterion

`spectralNeighborhood` proves `SpectralNeighborhoodStatement`. For an
$n$-dimensional matrix representation let

$$q_m(X)=\det(XI-(\rho(m)-I))=X^n+\sum_{i<n}a_i(m)X^i.$$

Use the set given by the finitely many strict inequalities
$\|a_i(m)\|<\varepsilon^{n-i}$. Evaluation of the universal characteristic
polynomial shows that each coefficient depends continuously on $m$.
Ultrametric open balls are closed, so the set is clopen. Cyclic invariance
of the characteristic polynomial of a product gives conjugation invariance.
For $\rho(m)-I$ nilpotent, $q_m-X^n$ is nilpotent and therefore zero over
the field. This gives the required inclusion, in particular at the identity.

If $z$ is a characteristic root of $\rho(m)$, the translation formula for
the characteristic polynomial gives $q_m(z-1)=0$. For any $y$ with
$\|y\|\ge\varepsilon$, each lower term $a_i(m)y^i$ has norm strictly less
than $\|y\|^n$. The ultrametric inequality, applied by finite induction,
gives the same strict bound on their sum, so $q_m(y)$ cannot vanish. The
argument works in every ultrametric normed extension, giving the required
bound for $z-1$.
