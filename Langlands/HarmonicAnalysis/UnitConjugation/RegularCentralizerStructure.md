# The centralizer slice at a regular element

`RegularCentralizerStructureStatement` concerns a regular element \(X\)
of a finite-dimensional semisimple algebra \(A\) over a characteristic-zero
field \(F\). The centralizer \(C\) is commutative and reduced. Its underlying
subspace complements the image of \([X,-]\), and it is spanned over \(F\)
by the elements \(zX^n\) with \(z\) in the center of \(A\).

Extend scalars to an algebraic closure. Semisimplicity and regularity
are preserved, and Wedderburn–Artin gives a product of full matrix
algebras. `RegularMatrixProduct` gives distinct-entry diagonal coordinates
of the regular element. The diagonal centralizer in these coordinates
is a product of copies of the algebraic closure. The original centralizer
embeds into this product and is therefore commutative and reduced.
Injectivity also descends the zero intersection of the centralizer and
commutator image. Rank–nullity then gives complementarity over \(F\).

By `CentralizerScalarExtension`, the center after extension is spanned
by the included central elements. For each exponent, right multiplication
by the same power of \(1\otimes X\) shows that extended central multiples
lie in the scalar extension of the original central-power span.
`SplitDiagonalCentralizer` says they generate the full centralizer after
extension. The order embedding on subspaces given by faithful scalar
extension descends the span equality to \(F\).

In Harish-Chandra's *Admissible invariant distributions on reductive
\(p\)-adic groups*, §1.1, Corollary 1.3, printed p. 6, supplies a common
regular Cartan neighborhood for tests supported in a fixed compact open
set. The complement gives the transverse direction for the conjugation
submersion on that neighborhood in §1.6, Lemma 1.19, printed p. 12.
