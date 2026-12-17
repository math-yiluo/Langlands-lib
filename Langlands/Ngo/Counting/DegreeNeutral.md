# The neutral group over a finite extension

`DegreeNeutralStatement` concerns the factor \(\#P^0(k')\) in the
formula between Proposition 8.1.13 and Corollary 8.1.14 of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, p. 140.

Let \(G\) be a locally finite type commutative group scheme over a finite
field \(k\), let \(H=G^0\), and let \(c\) be the component projection
on \(G(\bar k)\). Write \(\sigma\) for geometric Frobenius.
The statement asserts that, for every positive integer \(n\),
\[
 h\longmapsto h(\sigma^n h)^{-1}
\]
is surjective on \(\ker c\) and the set `FixedKernel c (σ ^ n)` of
\(\sigma^n\)-fixed elements of this kernel is finite.
For each finite extension \(E/k\) of degree \(n\) and each \(k\)-embedding
\(j:E\to\bar k\), the map from \(H(E)\) to this set given by coefficient
extension along \(j\) and the neutral inclusion is a bijection.
The notation `affinePoints` uses an affine test scheme and allows \(H\)
to be non-affine.

The principle is the same as in `NeutralPointStatement`. The neutral group
is of finite type and geometrically connected. One can therefore apply
Lang's theorem to its base change to the degree \(n\) extension. Relative
to the chosen embedding, geometric Frobenius for that field acts on the
geometric points by \(\sigma^n\) because \(\#E=(\#k)^n\). Rational point
descent for this automorphism gives exactly the indicated bijection.
The formulation keeps the geometric point group and component projection
fixed across all degrees.
