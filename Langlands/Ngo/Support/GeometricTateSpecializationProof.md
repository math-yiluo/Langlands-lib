# Comparing the abelian Tate quotients under specialization

`Langlands.Ngo.Support.geometricTateSpecialization` proves
[`GeometricTateSpecializationStatement`](GeometricTateSpecialization.md).
Write \(V\) for the Tate space over \(\overline{\mathbf Q}_\ell\),
\(p=V(q)\) for the special projection to \(V(A)\), and \(t=V(r)\)
for the generic projection to \(V(B)\). The map
\(\sigma:V(G)\to V(H)\) preserves the two polarizations.

## The forms on the abelian quotients

Smoothness and connectedness give quasi-compactness of the two groups by
`GroupScheme.quasiCompact_of_smooth_connected`. Applying
[`chevalleyDimensionFormula`](../../AbelianScheme/GeometricChevalleyProof.md)
to the given quotients gives
\[
  d=n+a=m+b,
\]
where \(n,m\) are the dimensions of the respective affine kernels and
\(a,b\) are the dimensions of \(A,B\). By
[`geometricChevalleyTate`](../../AbelianScheme/GeometricChevalleyTateProof.md),
\(p\) has a linear section, \(t\) is surjective and the two abelian
Tate spaces have dimensions \(2a,2b\).

By [`geometricTatePolarization`](GeometricTatePolarizationProof.md),
the polarizations descend to nondegenerate alternating forms
\(\alpha\) on \(V(A)\) and \(\gamma\) on \(V(B)\). Thus
\[
 \gamma(t\sigma x,t\sigma y)
   =\eta(\sigma x,\sigma y)=\omega(x,y)=\alpha(p x,p y).
\]

## One complement for all compatible actions

Fix any linear section \(\beta\) of \(p\) and set \(i=t\sigma\beta\).
The displayed identity gives \(\gamma(iu,iv)=\alpha(u,v)\).
In `stable_of_pairings`, the first application of
[`polarizedSpecialization`](PolarizedSpecializationProof.md) uses the
trivial group. Nondegeneracy of \(\alpha\) gives injectivity of \(i\)
and nondegeneracy of the restriction of \(\gamma\) to its image. Hence
\[
 U=\{z\in V(B)\mid \gamma(iu,z)=0\text{ for all }u\in V(A)\}
\]
is a complement of \(\operatorname{im}i\). This choice precedes the
quantifier over actions in `HasStableTateComplement`.

Now let \(\rho,\tau\) be compatible actions on \(V(H),V(B)\).
Given two vectors in \(V(B)\), lift them to \(x,y\in V(H)\) using
surjectivity of \(t\). Equivariance and invariance give
\[
 \gamma(\tau(g)t x,\tau(g)t y)
 =\eta(\rho(g)x,\rho(g)y)=\eta(x,y)=\gamma(t x,t y).
\]
Since \(\rho(g)\) fixes the image of \(\sigma\) pointwise,
\(\tau(g)t\sigma=t\sigma\). The second application of
`polarizedSpecialization`, now with \(\tau\), gives stability of the
same right orthogonal \(U\).

## The affine dimensions

Using one section of \(p\), injectivity gives \(2a\le 2b\), so
\(a\le b\). The common dimension formula then gives \(m\le n\).
By [`chevalleyQuotientUniqueness`](../../AbelianScheme/GeometricChevalleyInvarianceProof.md),
any witnesses \(\delta,\varepsilon\) to the affine dimensions of \(G,H\)
satisfy \(\delta=n\) and \(\varepsilon=m\). Thus \(\varepsilon\le\delta\).

The argument follows Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), Lemma 7.7.5, p. 130, with the
polarization and affine dimension of §§7.1.4–5, pp. 111–112. Ngô uses the
Galois action. Here the map and pairing compatibility are hypotheses, and
the stability argument applies to any group satisfying the stated action
conditions. Constructing specialization on stalks is a separate step.
The registered source is `ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
