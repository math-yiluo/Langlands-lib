# The value at zero from elliptic orbital germs on inner forms

Let \(A\) be a split central simple algebra of degree \(n\) over a
characteristic-zero nonarchimedean local field \(F\). Let \(B\) have the same
degree, with \(B \simeq M_m(D)\) for a division algebra \(D\). Fix a field
extension \(T/F\) of degree \(n\) embedded in both algebras. The unit group of
each image of \(T\) is an elliptic maximal torus. Generators \(a,b\) of \(T/F\)
give regular Lie algebra elements \(X=i_A(a)\) and \(Y=i_B(b)\).

`reducedTraceUnitHaar` uses the additive Haar measure self-dual for
\((x,y)\mapsto \psi(\operatorname{Trd}(xy))\), transported to the units with
the inverse left-multiplication modulus. The ambient measures on both sides
use the same nontrivial additive character \(\psi\). The stabilizer measures
are the images of one Haar measure on \(T^\times\). The compatible quotient
measures determine the additive orbital distributions.

`InnerFormEllipticGermIdentityStatement` assumes equality of the orbital
integrals of the two Schwartz–Bruhat tests at \(t^{2k}X\) and \(t^{2k}Y\) for
all sufficiently large \(k\), for \(0<|t|<1\). Dilation of the test functions
expresses those integrals on the fixed quotients at \(X\) and \(Y\). The
conclusion compares their values at zero by \((-1)^{n-m}\).

The formulation combines the elliptic identity germ formula in Rogawski,
*Representations of GL(n) and division algebras over a p-adic field*, Duke
Math. J. 50 (1983), Theorem 2.2, printed p. 171, with his trace normalization
and equality of Steinberg formal degrees in §3, printed pp. 175–177. The
elliptic identity germ is constant for each fixed measure on the torus.
Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61
(1990), §7, equations (7.4)–(7.5), printed p. 299, compares the degree-zero
terms of the germ expansions under dilation. Arthur and Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter I, Lemma 3.7, printed p. 27, uses the corresponding signed equality
at the identity for matching group tests.
