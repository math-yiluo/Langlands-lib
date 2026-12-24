# A local abelian extension for the splitting character

`PadicNorm.Statement` gives the field and character step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1252–1253, in the p-adic case.

Let \(K/F\) be a finite Galois extension of p-adic fields, with the
specified tower over \(\mathbb Q_p\). Its Galois group acts on the root
datum and commutes with the based twist. Write \(A=T/T^{\theta,0}\) for
the first torus of `TwistedTerms.terms` and \(d\) for its differential
to \(T/Z(\widehat G)\). Take a continuous equivariant character
\(\chi:K^\times\to A\) with \(d\chi=1\), as for the restriction of the
first coordinate of a twisted pair to the splitting field.

There are a continuous homomorphism
\(\phi:\mathbb C^\times\to A\) with image in the Galois fixed points
of \(\ker d\), an unramified continuous character
\(\eta:K^\times\to\mathbb C^\times\), and a finite abelian extension
\(E/K\) in the algebraic closure of \(K\), Galois over \(F\), such that
\[
  N_{E/K}(E^\times)
    =\{b\in K^\times\mid\chi(b)=\phi(\eta(b))\}.
\]
In particular, on the norm subgroup the splitting character agrees
with a character trivial on integral units, in fixed coordinates.
The norm is the field norm on units of the field. The unramified
condition uses the unit subgroup of the canonical valuation ring.

The book uses the product of the unit kernel and a power subgroup of
\(F^\times\) to choose the norm group. Here the choice is the full
subgroup of agreement with a fixed unramified character, which suffices
for the same restriction of \(\chi\).
