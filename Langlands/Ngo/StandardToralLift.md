# Lifting geometric quotient points to a standard position

`Langlands.Ngo.StandardToralLiftStatement` concerns the split pinning \(p\)
of a group over an algebraically closed field \(k\) satisfying
`GoodCharacteristic k p.base`. Write \(X\) for the character lattice of the
pinned torus and \(R=\operatorname{Sym}_k(k\otimes_{\mathbf Z} X)\).

Each \(k\)-algebra homomorphism \(a:R^W\to k\) extends to a homomorphism
\(x:R\to k\) represented by a tangent vector of the pinned torus. One may
choose it together with an additive functional \(l:X\to\mathbf Q\)
nonnegative on the pinned simple roots such that for every root \(\alpha\)
\[
 x(1\otimes\alpha)=0 \quad\Longleftrightarrow\quad l(\alpha)=0 .
\]
Here \(1\otimes\alpha\) denotes its image in the symmetric algebra.
The sign condition concerns the rational functional alone, even in
positive characteristic.

This is a derived step toward the reduction to the centralizer of the
semisimple part in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, §2.3, p. 32. Choosing the lift leaves the invariant values fixed
and puts its vanishing roots on a face of the chosen chamber. No
regularity or discriminant condition on \(a\) is assumed.
