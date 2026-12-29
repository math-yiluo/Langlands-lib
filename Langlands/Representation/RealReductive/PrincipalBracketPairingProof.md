# Principal bracket pairing by trace duality

`principalBracketPairing` works with a prescribed grading element
\(D\) in the orthogonal complement of the split centre, with every simple
root taking value one.

Decompose a homogeneous vector into root spaces, separating the roots
taking its eigenvalue on \(D\) from all other weights by independence of
eigenspaces, as in `ZeroLeviRho`. Positivity on \(D\) implies positivity on
the regular element because \(D\) lies in the open chamber. Each positive
root has positive integral value on \(D\) by the simple root expansion.
Thus a root of value one cannot be the sum of two positive roots. This
identifies the degree-one space as the sum of simple root spaces and puts
every positive degree in the nilradical.

Extend the given form \(f\) linearly to the ambient algebra. Write \(T\)
for the trace form. On each simple root space represent \(f\) by a
vector \(X_i\) under the positive form \(T(X^\dagger,Y)\). This is possible
by injectivity and equality of dimensions with the dual. The \(X_i\)
are nonzero by hypothesis. Invariance of \(T\), applied to an element
of the split part separating two distinct roots, proves orthogonality.
Consequently \(S=\sum_i X_i^\dagger\) represents \(f\) under \(T\) on
the entire degree-one space. `principalLowering` gives injectivity of
\(\operatorname{ad}S\) on each positive degree.

For \(k>1\) let \(Z\) represent \(f\) on degree \(k\) under the positive
form and put \(W=[S,Z]\). Both \(S^\dagger\) and \(W\) have positive
degree. The bracket hypothesis and invariance give
\[
  0=f([S^\dagger,W])=T(Z^\dagger,[S^\dagger,W])=T(W^\dagger,W).
\]
Hence \(W=0\) and then \(Z=0\) by injectivity.

Finally, for nonzero \(X\) of degree \(k>0\), take \(Y=[S,X]^\dagger\)
of degree \(1-k\). Since \([X,Y]\) has degree one, the desired value is
\(T(S,[X,Y])=T([S,X],Y)>0\) by injectivity and positivity.
