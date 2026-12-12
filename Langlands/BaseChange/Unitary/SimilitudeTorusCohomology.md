# Cohomology of the similitude norm resolution

For a tower of finite field extensions \(P/K/k\) and a field \(F\) over
\(k\), the norm resolution sends \((b,a)\) to \(N(b)/a\). Here \(b\) is
a unit in \(P\otimes_K(K\otimes_k F)\), \(a\in F^\times\), and \(N\) is
the determinant norm with values in \((K\otimes_k F)^\times\). Its image
is the product of the norm image and the scalar image.

`SimilitudeTorusCohomology` describes this quotient when the norm is
surjective after extension to a finite Galois field \(E/F\). The quotient
over \(F\) is isomorphic to the first cohomology of
\(\operatorname{Gal}(E/F)\) on the kernel of the resolution over \(E\).
If \(x\) lifts a unit \(u\) over \(F\) to the ambient group over \(E\),
the isomorphism sends the class of \(u\) to the class of
\(\sigma\mapsto x/\sigma(x)\).

This is the norm-resolution calculation behind the regular-centralizer
cohomology in Clozel, *The fundamental lemma for stable base change*,
Duke Math. J. **61** (1990), §6.2, pp. 285–288. The statement uses a
finite Galois extension and the explicit boundary convention for a
relative invariant.
