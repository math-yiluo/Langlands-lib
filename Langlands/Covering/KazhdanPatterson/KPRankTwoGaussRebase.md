# Rebasing the rank-two Gauss comparison

Twisting the local Gauss character by the complex parameter \(s\) and its
Hecke extension by \(|\cdot|^{-ns}\) translates the spectral variable of the
normalized series by \(s\). The proof multiplies the coefficient twists and
uses translation of the finite \(L\)-function.

`HasKPRankTwoGaussLocalComparison` records a comparison with the normalized
series in the Eisenstein convergence chamber, together with local holomorphy
or a bound after clearing the root parameter at the base point of that
comparison. This is the data needed from the finite Whittaker coefficient
in the continuation argument of §II.3. The local bound corresponds to the
finite-\(L\)-normalized limit in Corollary II.2.4.

Suppose the comparison is supplied for all norm twists. To study a parameter
\(a\) in the two-dimensional parameter space, translate the comparison for
the twist \(s=a_0-a_1\) by \(a\). The translated and original comparisons
agree in the Eisenstein convergence chamber by the translation formula
for the series. Scalar meromorphic uniqueness gives equality on their
common holomorphy domain. Continuity and density then transfer the
holomorphic representative or the local bound to the original domain.
`exists_kpGaussNormLineContinuation_of_rebased_comparison` uses this transfer
and the strong-chamber implication to obtain the one-variable continuation.

[Kazhdan and Patterson, *Metaplectic forms*, Corollary II.2.4 and §II.3](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
