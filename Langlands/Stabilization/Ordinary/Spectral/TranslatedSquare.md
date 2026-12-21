# Translated squares of compactly supported tests

Arthur's *A stable trace formula* III, §9, pp. 131–132 uses independence of
ordinary characters in passing from (9.1) to Global Theorem 2(a). This file
constructs the operators used in the sufficient condition `HasTranslatedSquares`
of `UnitaryIndependence`. The construction is a derivation for that argument.

Let \(H\) be a Hausdorff topological group with its Borel measurable space
and a measure \(\mu\) finite on compact sets. For \(f\in C_c(H,\mathbb C)\)
and \(g\in H\), `translatedSquare` is the function

\[
 h_g(x) = \int_H \overline{f(y)}\, f(g^{-1}yx)\,d\mu(y).
\]

It is continuous and compactly supported by
`compactlySupportedLeftTranslateAverage`, applied to \(y\mapsto y^{-1}g\)
and the pointwise conjugate of \(f\).

Suppose in addition that \(H\) is second countable and \(\mu\) is left
invariant. For an ordinary `UnitaryModel` let \(\pi\) be its action on the
irreducible copy and write \(A(f)=\int f(y)\pi(y)\,d\mu(y)\), interpreted
on vectors. Then `integrated_translatedSquare` gives

\[
 A(h_g)= A(f)^*\,\pi(g)\,A(f).
\]

Indeed, `integrated_adjoint_apply` first identifies \(A(f)^*w\) with
the integral of \(\overline{f(y)}\pi(y^{-1})w\). Pairing with a vector
\(z\) reduces the formula to
\(\langle\pi(y)z,w\rangle=\langle z,\pi(y^{-1})w\rangle\) by unitarity.
Both vector integrands are continuous with compact support. The formula
for integrating an average of left translates then gives the adjoint
integral with \(w=\pi(g)A(f)x\) on each input vector \(x\).
In particular there is no change of variables by inversion in \(\mu\).

`hasTranslatedSquares_of_closed` applies the identity to a test set \(U\)
and a set of irreducible unitary classes. Assume that each class has
nonzero \(A(f)\) for some \(f\in U\), that \(h_g\in U\) for every
\(f\in U\) and \(g\in H\), and that all the selected classes act by
trace-class operators on \(U\). These hypotheses imply `HasTranslatedSquares`
and hence independence for pointwise summable expansions on \(U\).
The lemma leaves verification of the three hypotheses for specific
adelic tests to the application.
