# Removing norm corrections from equivariant extensions

`GeometricAdeles.geometricNormExtension` proves `GeometricNormExtensionStatement`.
Let \(i:X\hookrightarrow Y\) be the given inclusion of Galois lattices and
choose \(n>0\) with \(nY\subset iX\). Write \(E\) for the fixed splitting
field, \(C_E\) for its idèle class group, and \(p\) for the given map
from \(X\) to the geometric class group.

## Descent to a fixed group

Every value of \(p\) is fixed by the absolute Galois group over \(E\),
since this group acts trivially on \(X\). In `descend_map`, `exists_upClass`
gives preimages in \(C_E\), and injectivity of `upClass` gives a unique
equivariant homomorphism \(q:X\to C_E\) with these values. The same argument
applies to any equivariant map on \(Y\) supplied by the hypothesis.

Let \(S\subset C_E^X\) be the subgroup of restrictions along \(i\) of
equivariant homomorphisms \(Y\to C_E\). It is closed in the product
topology by `isClosed_class_extensions`. Write \(N\) for `splitNorm`,
the continuous homomorphism taking a function on \(X\) to the product
of its Galois translates. For a homomorphism \(a:X\to C_E\), \(N(a)\)
is an equivariant homomorphism. Thus \(N(a)^n\in S\), since one can
evaluate \(N(a)\) on the unique preimage of \(ny\) to define the
extension at \(y\). This is `norm_power` applied to homomorphisms given
by their basis values.

## Approximation on a basis

Given a neighborhood \(U\) of \(1\) in \(C_E\), `smallClassNorm` gives a
finite Galois extension \(L/F\) above \(E\) with
\(N_{L/E}(C_L)\subset U C_E^n\). Apply the hypothesis over \(L\),
obtaining an equivariant map on \(Y\) and a homomorphism \(v:X\to C_L\).
Set \(w=N_{L/E}\circ v\). Grouping the factors of the lattice norm over
the cosets of \(\operatorname{Gal}(L/E)\) gives `upClass_latticeClassNorm`.
After descent of the map on \(Y\), injectivity of `upClass` then yields
\[
  q/N(w)\in S,\qquad w(x)\in U C_E^n\quad(x\in X).
\]

In `remove_corrections`, choose a finite integral basis \(b\) of \(X\)
and let \(P(a)\) be the homomorphism with basis values \(a\).
The map \(a\mapsto q/N(P(a))\) is continuous and takes \(1\) to \(q\).
If \(q\notin S\), closedness gives a product neighborhood of \(1\) on
which this map misses \(S\). Intersect the finitely many coordinate
neighborhoods to obtain a single \(U\) that works in every coordinate.
For \(w\) as above write \(c_j=w(b_j)\) and choose \(d_j\) with
\(c_j/d_j^n\in U\). Since \(P(c)=w\), the image of this tuple is
\[
   q/N(P(c/d^n))=(q/N(w))\,N(P(d))^n\in S,
\]
a contradiction. Consequently \(q\in S\). Composing a corresponding
extension on \(Y\) with `upClass` gives the desired exact extension of \(p\).
