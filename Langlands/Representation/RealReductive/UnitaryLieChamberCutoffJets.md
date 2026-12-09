# Derivatives of the chamber cutoff transform

For an ordered chamber meeting the positive angle cone, write \(T\) for the
chamber collision distribution and \(L_\phi\) for its cutoff pairing with
a scalar test \(\phi\). Then \(L_\phi\) is smooth on the positive dual
cone. For a positive covector \(\ell\) and directions \(v_1,\ldots,v_j\),
its \(j\)-th Fréchet derivative evaluated in these directions is \(T(F)\)
for any compactly supported smooth \(F\) that agrees on the positive cone
with
\[
X \longmapsto
\left(\prod_{r=1}^j v_r(X)\right)\phi^{(j)}(\ell(X)).
\]

`unitaryLieCutoffAmplitudeTest` multiplies a scalar pullback by a smooth
amplitude and by a bump on the matrix space. A bump supplied by
`exists_unitaryLieChamberCutoffBump` works for all nearby covectors and
all orders of the scalar derivative because differentiation preserves the
support inclusion in \(\operatorname{supp}\phi\).

The fixed-support pairing theorem differentiates this local family inside
the functional. The chain rule adds a covector factor and differentiates
the scalar test once. Induction, using evaluation of a multilinear
Fréchet derivative in its first direction, gives the displayed formula.
Cone support identifies the result for every representative.
