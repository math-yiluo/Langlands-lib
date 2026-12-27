# Smooth normalized constant terms on twisted spaces

`Archimedean.ParabolicStatement` is the smooth version of the test and
orbital comparisons in
[ParabolicIntegral](../SimultaneousTransfer/ParabolicIntegral.md).
It uses the same right conjugation convention and the test integral of
Waldspurger, *La formule des traces locale tordue*, §5.4, p. 125.
The extension here concerns smooth compactly supported tests on real
manifolds, including real manifolds underlying complex points.

## The integral

Let \(X,Y\) be topological twisted spaces under \(G,M\).
`ParabolicChart` provides the embedding homomorphism \(i:M\to G\)
(continuous and injective), a map \(j:Y\to X\) compatible with both
actions, a closed subgroup \(U\), a compact subgroup \(K\), and Haar
measures \(du,dk\). The map \((y,u)\mapsto j(y)u\) is a closed embedding.
Conjugation by \(j(y)\) restricts to an automorphism of \(U\) carrying
\(du\) to \(r(y)^{-2}du\), where \(r(y)>0\) is `root`.

For a continuous character \(\chi:G\to\mathbb C^\times\), put
\[
 f_P(y)=r(y)\int_{U\times K}\chi(k) f(k^{-1}j(y)u k)\,du\,dk.
\]
The unipotent variable multiplies \(j(y)\) on the right. Only \(k\)
acts by conjugation in this formula.

`ParabolicTestStatement` gives a complex linear map \(f\mapsto f_P\)
on smooth compactly supported tests. It assumes smoothness of \(r\)
viewed as complex valued and of the coordinate map
\((y,g,h)\mapsto h^{-1}j(y)g h\) on \(Y\times G\times G\).
The Lie coordinates of the integrating subgroups and derivatives of
the character are unnecessary. Compactness of \(K\) and the closed
embedding allow the integration to be confined to one compact set
depending only on the original support.

## Comparison of orbital integrals

`ParabolicOrbitStatement` uses any continuous \(f\) with integrable
ambient weighted orbit integrand. The ambient and Levi measures
satisfy the Iwasawa formula for \((m,u,k)\mapsto i(m)uk\).
The orbital integrals at \(p\in Y\) and \(j(p)\in X\) use subgroups
of their stabilizers identified via \(i\) by a measure-preserving
topological group isomorphism, with quotient measures given by the
Weil formulas. Assume \(\chi\) is trivial on \(U\).

For \(y=m^{-1}pm\) the `Jacobian` condition requires \(r(y)=r(p)\)
and says that the map
\[
 u\longmapsto \operatorname{Ad}(j(y))^{-1}(u^{-1})\,u
\]
pushes \(du\) to \(a^{-1}du\) for a fixed \(a>0\).
If \(d_G=d_M r(p)a\), the conclusion is
\[
 d_M O_p^{\chi\circ i}(f_P)=d_G O_{j(p)}^\chi(f).
\]
The orbital integrals use the zero convention if the corresponding
character is nontrivial on the subgroup. Geometric verification of the
Jacobian, the discriminant relation and the measure hypotheses for a
particular Levi remains separate from this analytic comparison.
