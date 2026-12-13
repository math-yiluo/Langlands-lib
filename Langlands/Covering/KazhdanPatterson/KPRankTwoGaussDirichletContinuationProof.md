# Continuation of the Gauss series on a norm line

The conclusion after Theorem II.3.3 in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§II.3, p. 134, concerns variation of the Gauss character. Here the variation
is \(\varphi_s(a)=\varphi(a)|a|^{-s}\).
`kpRankTwoGaussDirichletContinuation` proves the assertion on this line.
It works with the completed coefficient in Theorem II.2.3, retaining the
complex Jacquet factors in the comparison.

## Global inputs on the rank-two cover

`gaussAnalyticInputs` uses `kpEisensteinContinuationKFinite` and the
rank-two product theorem `kpRankTwoEisensteinWhittakerProductStatement`.
It obtains the exceptional residue by combining limit equivariance,
holomorphy of the exceptional constant term and the constant term
principle through `kpExceptionalResidueKFiniteStatement_of_inputs`.

For Whittaker continuation the proof works on the chosen rank-two cover.
The only positive root is simple. On its divisor both normalized Weyl
operators fix each flat value, giving the cancellation needed for
normalized holomorphy in `KPRankTwoGaussDivisor`. The passage to compact
uniformity and integration in `KPRankTwoGaussUniform` gives
`gaussWhittakerContinuation`. These results apply to sections finite
under the archimedean compact subgroup.

## The comparison at each twist

Fix \(s\) and write \(\sigma_s=\sigma+\operatorname{Re}s\).
The Hecke extension at this base point is
\(\chi_s=\chi\|\cdot\|_{\mathbb A}^{-ns}\).
Use the rank-two cover with \(c=0\) and coefficient character
\(\varepsilon^{-1}\), so the finite Gauss expansion has character
\(\varepsilon\). Choose deep levels at \(S\) and form the rational
torus sum of the test tensor. The complex vectors make this section
compact-finite. Rational invariance converts evaluation at the diagonal
lift of \(\operatorname{diag}(X,1)\) to evaluation at the identity with
additive character \(y\mapsto\psi(Xy)\).

Write \(d=\nu_0-\nu_1\), let \(W\) be this Whittaker coefficient, and
let \(\Lambda\) be the completed L-function of the root character.
The rank-two product formula and the finite expansion give
\[
 H(\nu) Q(\nu)=M(\nu)G(s+d),\qquad Q(\nu)=\Lambda(1+nd)W(\nu)
\]
on the comparison domain for \(\sigma_s+\operatorname{Re}d>2\).
Here \(G\) denotes the original norm-twisted series. The translation by
\(s\) follows from `kpGaussDirichletSeriesNormTwist_rebase`. The entire
factor \(H\) cancels the extra Euler and archimedean factors in the
completed product. The entire factor \(M\) contains the product formula
constant, the measured finite expansion constant and the continued
complex Jacquet values. The finite integer rings have positive measure,
and the complex families are chosen anew at each base point so that
\(M(0)\ne0\).

## Local bounds and restriction to one variable

Use \(HQ/M\) on the open dense domain where the quotient is defined
and \(\Lambda\) is analytic at \(nd\) and \(1+nd\). When \(\sigma_s>1\),
the nonexceptional case gives a holomorphic representative near zero.
In the exceptional case the Whittaker residue formula gives a finite
limit for \(Q/\Lambda(nd)\). Since \(nd\,\Lambda(nd)\) has a finite
limit, \(d\,HQ/M\) is locally bounded on the domain.

`exists_kpGaussNormLineContinuation_of_rebased_comparison` identifies the
translated comparisons by meromorphic uniqueness on their common domains.
This transfers the estimates at zero to all base points. Holomorphy of
the Gauss series and the identity principle extend agreement from the
Eisenstein chamber to \(\sigma+\operatorname{Re}d>3/2\).
Agreement there also gives invariance under translation along the kernel
of \(d\). This allows restriction to the norm line even if the original
dense open domain misses that line.

The resulting one-variable function in meromorphic normal form agrees
with \(G\) throughout its convergence half-plane. In \(\sigma_s>1\)
the local bound gives order at least \(-1\), and a negative order
requires the root character at \(s\) to be the idèle norm. Equivalently
\(\chi_s=\|\cdot\|_{\mathbb A}^{-n-1}\), which forces
\(\varphi_s(a)=|a|^{-(1+1/n)}\) under the convention of p. 132.
