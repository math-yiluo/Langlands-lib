# Trace comparison on the zero group for twisted induction

`LeviTraceStatement` is a step in the direction of the descent formula in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, V.1.2, p. 471. It concerns the individual Levi trace in the compact
picture. The full group comparison of measures and the identification of
the fibre weight with an intertwining family are separate issues.

Use the real reductive model \(R\), parabolic pair \(P\), unitary Hilbert
representation \(\sigma\) of `P.zeroLeviSubgroup` with separable space \(E\),
and complex split exponent \(\nu\). Take a topological twisted space with
base point \(\delta\), a continuous unitary character \(\omega\), and a
unitary \(U\) on \(E\) satisfying `CompatibleInductionTwist` for
\(\operatorname{Ad}(\delta),\omega\). This requires preservation of the
maximal compact \(K\) and the inducing subgroup and the twisted relation
for the normalized inducing representation. Use Borel structures as in
`TwistedLeviKernelStatement`, with Haar measures \(dm,da,dn,dg\) on the
zero group of the zero Levi, split slice, nilradical and ambient zero group
respectively. Write \(dk\) for probability Haar measure on \(K\).

There is a twisted action on normalized induction, isometric at \(\delta\),
with operator \(\tau\) there. There are a topological group automorphism
\(\theta\) of \(K\) restricting \(\operatorname{Ad}(\delta)\) and a positive
\(c\) such that \(dg\) is \(c\) times the pushforward by
`P.inducingSliceCompactMul` of `P.leviSliceProductMeasure` for \(dm,da\)
followed by product with \(dn\) and \(dk\).

For any `TestFunction R χ` and continuous compactly supported function
\(F\) agreeing with it on the zero group, define
\[
 g(m)=\int c\,\omega(k)\,
 C_{\nu,F}(k^{-1},\theta(k^{-1}),m,(a,n))\,dk\,da\,dn,
\]
where \(C\) is `P.inducedLeviTestCoefficient`, including the normalized
exponential factor. This function belongs to `TestFunction P.zeroLevi χM`
for every split character of the zero Levi, whose split component is
trivial. In particular it is smooth and compactly supported.

Write \(I=\pi(F)\tau\) for the composition of the twist with the
integrated action on the induction space, applying the twist first.
Let \(D\) be a subspace of \(E\) and \(W:D\to E\) a linear operator with
closed graph in \(E\times E\). Suppose \(T\) is trace class
on the induction space and for a dense set of inputs \(v\), almost
everywhere in the compact model,
\[
 (Iv)(k)\in D,\qquad W((Iv)(k))=(Tv)(k).
\]
Then the map
\[
 x\longmapsto W\left(\int g(j(m))\,\sigma(j(m))Ux\,dm\right),
 \qquad j=\texttt{P.zeroLeviZeroGroupEquiv},
\]
is defined everywhere, bounded and trace class on \(E\), and its trace is
\(\operatorname{tr}(T)\). The exceptional null sets in the hypothesis may
depend on the input.
