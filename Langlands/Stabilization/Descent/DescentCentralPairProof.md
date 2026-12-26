# Independence and multiplication of the local central pair

`descentCentralPair` proves `DescentCentralPairStatement`. It implements
the local calculation of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.6, p. 883, by reducing the
two decompositions to one for the fixed quotient.

The private predicate `Presents z y t` says that the total cycle \(t\)
has the form \((1,f,z)\) with \(b(f(\sigma))=y\sigma(y)^{-1}\) for all
\(\sigma\). For \(g=c(z)\pi(y)\) fixed, `exists_presents` uses
\[
 \pi(y\sigma(y)^{-1})=c(\gamma_\sigma(z)/z)
\]
to lift \(y\sigma(y)^{-1}\) to \(f(\sigma)\in B\).
Injectivity of \(b\) descends local constancy of the boundary to \(f\)
and proves the cocycle identity after multiplication in the commutative
group \(B\). Injectivity of \(c\) gives the last total cycle equation.
Thus \((1,f,z)\) represents a class in `D.H0`.

`mul_presents` multiplies representatives using centrality of the lifted
boundaries. To compare two presentations \(c(z)\pi(y)=c(w)\pi(x)\),
`compare_presents` writes \(x=b(r)y\) since \(\pi(xy^{-1})=c(w^{-1}z)\)
lies in the image of \(c\), whose preimage under \(\pi\) is \(b(B)\).
It follows that \(z=w\,D.g(r)\).
The first cycle divided by the second equals `D.boundary (1,r)`, with
middle component \(\beta_\sigma(r)/r\). This proves equality of classes
in the quotient. Choosing one presentation for each fixed point now
gives a multiplicative map which sends the identity to the identity.

Finally \(c(z)\pi(y)=c(w)\pi(x)g\) gives
\(g=c(z/w)\pi(x^{-1}y)\). The boundary of \(x^{-1}y\) is central by
the existence argument, so conjugating it by \(\sigma(x)\) fixes it.
The conjugate is exactly \(\sigma(x)x^{-1}y\sigma(y)^{-1}\).
This proves `pair_iff`, which extends the class formula to every pair.
Taking \(w=x=1\) forces uniqueness of the homomorphism.
