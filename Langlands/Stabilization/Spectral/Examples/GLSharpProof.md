# Local calculation for twisted GL(n)

`glSharp` proves `GLSharpStatement`, expanding the local construction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.8.3, p. 1244. It works in a positive-rank `GLChart` over a field \(k\)
of characteristic zero. The character correspondence here is algebraic.

The matrix centre consists of scalars. Inverse transpose inverts a scalar
and the signed antidiagonal commutes with it. Since the scalar embedding
is injective in positive rank, the fixed centre consists of the signs.
Two scalar roots of the same square differ by an element of this centre.
A Galois conjugate of a root of \(z\in k^\times\) has the same square,
so the class of the root is rational and independent of the choice.

To generate the sharp group, lift a sharp point to a geometric matrix
\(g\). Each Galois conjugate of \(g\) is \(g\) multiplied by a sign.
Choose a nonzero entry \(r\) of \(g\). It transforms by the same sign,
so \(r^2\) and \(r^{-1}g\) descend to the base field. This gives the
factorization into a root class and an ordinary rational image. Descent
of a rational scalar matrix also gives `scalar_exists`. In the twisted
conjugation formula \(x^{-1}p\theta(x)\), taking \(x=rI\) gives
\((r^2 I)^{-1}p\). The theorem `sharpPoints` makes the computation
independent of the lift.

If a scalar root class lies in the ordinary rational image, then its
scalar lift differs from a rational matrix by a sign. The scalar itself
is therefore Galois fixed, and its square is a square in \(k^\times\).
Now suppose one point has decompositions \(aP=bQ\), where \(a,b\) are
root classes for \(z,w\) and \(P,Q\) are ordinary rational images.
The classes are central and \(b^2\) is an ordinary rational image.
Hence \(ab=QP^{-1}b^2\) is an ordinary rational image as well. It is a
root class for \(zw\), so \(zw\) is a square. Any quadratic character
\(\mu\) then satisfies \(\mu(z)=\mu(w)\). The proof of `character_exists`
assigns this common value to the point and verifies multiplicativity by
multiplying decompositions. The resulting homomorphism is trivial on
ordinary rational images and takes the prescribed values on root classes.
Generation gives uniqueness.
