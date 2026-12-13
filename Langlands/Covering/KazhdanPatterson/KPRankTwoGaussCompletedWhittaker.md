# Local control from the completed rank-two Whittaker coefficient

Theorem II.2.3 of Kazhdan and Patterson, *Metaplectic forms*, §II.2,
pp. 120–121, studies the Whittaker coefficient of the continued Eisenstein
series for a nontrivial continuous adelic additive character trivial on the
rational diagonal. This module specializes its first and third assertions
to the single positive root of \(\mathrm{GL}_2\).

`kpRankTwoWhittakerAtOne` evaluates the adelic Whittaker coefficient at the
identity. For such a coefficient \(W(\nu)\), let \(d(\nu)=\nu_0-\nu_1\) and
\(t(\nu)=n d(\nu)\). The definition `kpRankTwoCompletedWhittaker` gives
\(Q(\nu)=\Lambda(1+t(\nu))W(\nu)\), where \(\Lambda\) is the completed root
L-function. The set `kpRankTwoCompletedWhittakerDomain` restricts the open
dense domain of \(W\) to the parameters where \(\Lambda\) is analytic at
both \(t(\nu)\) and \(1+t(\nu)\).

`hasKPRankTwoGaussLocalComparison_of_completedWhittaker` assumes that on
the Eisenstein convergence chamber \(HQ=M\cdot(G\circ d)\), where \(H\)
and \(M\) are entire and \(M(0)\ne0\). The factor \(H\) allows the
normalization by reciprocal archimedean factors. The theorem also assumes the existence of the requisite
Eisenstein residue when the inducing character is exceptional. The result
is `HasKPRankTwoGaussLocalComparison` for \(G\). Its exceptional case
is precisely that the root-power character is the idele norm.

The intermediate theorem `hasKPRankTwoGaussLocalComparison_of_rankTwoControl`
uses only meromorphy, regularity and the exceptional limit for the coefficient.
It also applies when the section space is restricted by compact finiteness.

The proof uses \(HQ/M\) on the portion of the domain where \(M\ne0\).
The affine pullbacks of the analytic locus of \(\Lambda\) are open and
dense, and the holomorphic identity theorem gives density of the
nonvanishing locus of \(M\). The completed L-function pole theorem
supplies local meromorphic presentations of the shifted factor. These
combine with presentations of \(H\), \(W\) and \(1/M\).

When the base point is in the positive chamber and the character is
nonexceptional, Theorem II.2.3 gives a holomorphic representative of \(Q\)
near the origin. Multiplication by \(H/M\) preserves holomorphy there. In the
exceptional case the same theorem gives a finite limit of \(Q/\Lambda(t)\)
on the stated domain. The simple pole of \(\Lambda\) at zero gives
eventual nonvanishing of \(\Lambda(t)\) on that domain and a finite limit
of \(t\Lambda(t)\). Multiplying these limits by \(H\) and dividing by
\(nM\) gives the local bound for \(d\,HQ/M\).
