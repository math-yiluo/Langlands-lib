# A polynomial selector for semisimple descent

Let \(A\) be a finite-dimensional algebra of positive dimension over a
complete, perfect, nontrivially normed ultrametric field \(F\). Write \(\chi_X\) for the characteristic
polynomial of left multiplication by \(X\) on \(A\). Near the coefficients
of \(\chi_{X_0}\), `semisimplePolynomialSelector` gives a continuous family
of polynomial expressions in \(X\), with the coefficients of \(\chi_X\) as
parameters. Each selected element is a root of the same separable
polynomial. The selected element at \(X_0\) is semisimple and its
difference from \(X_0\) is nilpotent.

The proof takes the Jordan–Chevalley decomposition of the distinguished
root in the companion algebra of \(\chi_{X_0}\). The minimal polynomial
of the semisimple part under left multiplication is separable. The
continuous companion root result extends that root to a family over an
open coefficient neighbourhood, which can be shrunk to a clopen ball.
Cayley–Hamilton gives an algebra homomorphism from each companion algebra
to \(A\) sending its distinguished root to \(X\). These homomorphisms
carry the companion root equations, and at \(X_0\) the nilpotent
difference, to the asserted equations in \(A\).

The construction is used for the semisimple centralizer neighbourhood in
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (AMS, 1999), Corollary 2.3, printed pp. 14–15. The characteristic
coefficients make the choice compatible with conjugation.
