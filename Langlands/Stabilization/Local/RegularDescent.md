# Reducing regular comparison to elliptic representatives

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.5, pp. 1164–1165, reduce the comparison at a strongly
regular element to the elliptic case by descent. `RegularDescent.Statement`
makes this step explicit over a nonarchimedean local field of characteristic
zero. It works with any set \(S\) of representatives satisfying the
coverage condition below. The application takes \(S\) from the elliptic
piece for the fixed Levi.

Fix a triplet on \(G\), a Levi chart \(L\) for \(M\) in \(G\), comparison
inputs \(C\) and an induction domain \(P\). Assume the character of \(M\)
has norm one. The only comparison hypothesis is `PadicInduction.Proper`
for `RegularAssertion P` in \(G\). This gives the identity inside every
proper ambient Levi on distributions with finite rational orbit support
regular in the inducing Levi. The hypothesis on larger Levis inside
\(G\) is unnecessary for this reduction.

`Covers` requires each rational conjugacy class in the ambient strongly
regular locus of \(M\) to meet \(S\) or to have a representative \(q\)
as in `FromProper`. In the latter case \(q\) comes from a regular
point \(r\) in a proper Levi \(R\) of \(M\). We require the
`Twisted.InducedRows` data for \(R\subset M\subset G\), including the
ordinary formula and the individual endoscopic formulas, compatible
constant terms and transfer, and the prior and domain conditions on
intermediate rows of split space different from \(\mathfrak a_G\).
An intermediate ambient isomorphism must give \(\mathfrak a_G\).
These are hypotheses on available charts and descent formulas. The
statement does not construct them.

`Inputs` names the support, regular spanning, induction, descent
geometry and endoscopic induction statements. We also use `DescentLaws`
for normalized constant terms. With these inputs, put
\[
 d(q,f)=I_M^G(q,f)-I_M^{G,\mathcal E}(q,f)
\]
in the coordinates of \(C\), evaluated at the normalized orbital mass.
For each test class \(f\), `PadicKey.Agrees C f` is equivalent to
\(d(q,f)=0\) for all \(q\in S\). Moreover the measured identity
`EndoscopicWeightedIdentityRegular C` on the entire regular distribution
space is equivalent to this vanishing for every \(f\). The first
equivalence also applies to a single test satisfying a support restriction.
