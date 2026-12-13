# Integral balls in a simple relative root group

`UnramifiedSimpleRootBalls` states a geometric property of a rational Borel and root model. For a simple index \(i\) and any level representative \(n\) of its reflection, put \(V=U\cap n\bar U n^{-1}\). For \(x\in V\) the statement asks for a decomposition \(n^{-1}x=p\kappa\), with \(p\) in the Borel and \(\kappa\) in the level, such that the valuation of the torus projection of \(p\) is \(d(x)\alpha_i^\vee\) for a nonnegative integer \(d(x)\). Here \(\alpha_i^\vee\) is `R.coroot i` in the supplied lattice coordinates.

For the Haar measure giving the level in \(V\) mass one, the sets \(d\le m\) must be measurable and have volume
\[
 q_i^m q_{i/2}^{\lfloor m/2\rfloor}.
\]
Thus in a reduced direction of residue degree \(f\) the volume is \(q^{fm}\). In a multipliable direction of degree \(f\) the volume is \(q^{f(m+2\lfloor m/2\rfloor)}\). In particular the jump ratios alternate between \(q^f\) and \(q^{3f}\), beginning with \(q^f\).

This formulation isolates the root filtration calculation underlying Casselman, *The unramified principal series of p-adic groups I. The spherical function*, §1, printed pp. 390–392 (translation, successive indices and choice of compact), and §3, Lemma 3.2, pp. 398–399 (the even and odd shells). The sublevel volume multiplies the successive indices starting at the integral subgroup. The translation is expressed using the valuation on actual torus points, and the two indices use the root model's multiplicities. This is a derived statement for the supplied integral models. This module contains no proof.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
