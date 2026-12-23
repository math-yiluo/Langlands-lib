# Change of Fourier data for a nonstandard triple

Fix a `LeviTriple` over a characteristic-zero nonarchimedean local field. Let $(P,Q)$ and $(P',Q')$ be two pairs of analytic kernels satisfying [compatibility](Analysis.md) for this triple. Each pair has a common additive character, and that character may change between the pairs. The pairings and Haar measures may also change subject to compatibility.

`NonstandardChangeStatement` asserts the equivalence of the two [pointwise comparisons](Comparison.md), including the existence of rational orbit presentations on the indicated stable classes. It also asserts that whenever there is at least one corresponding pair of rational regular elements,
$$
\gamma(P')\gamma(Q)=\gamma(P)\gamma(Q').
$$
The second assertion is independent of the truth of the pointwise comparisons. Existence of such a pair gives a Cartan on each side where both compatibilities can be used.

The model for the change of Weil indices is J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§3.1–3.2, pp. 162–165, especially the symmetric root contributions on pp. 164–165. For a corresponding pair the Cartan quadratic phases agree across the two groups, both before and after the change. For a root $\beta$ on the second side the triple gives $\beta(jX)=b_\beta\alpha(X)$ for the corresponding root $\alpha$ on the first. Hence when $X$ and $X'$ are regular,
$$
\frac{\beta(jX')}{\beta(jX)}=\frac{\alpha(X')}{\alpha(X)}.
$$
This is the reason to expect cancellation also for the changes in the symmetric root contributions. The [single-group change formula](Change.md) contains a quotient of Cartan density factors. In the nonstandard comparison each of the two slots has a corresponding Cartan on the other side, so compatible measures give matching quotients.

This extension uses the nonstandard correspondence and measure convention of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue* (manuscript of 15 May 2006), §1.7, pp. 13–15 and §3.10, p. 39. The pointwise equivalence and the equality of changes of Weil index are derived assertions. Neither postulates matching of test functions.
