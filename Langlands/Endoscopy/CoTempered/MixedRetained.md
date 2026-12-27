# Ordinary parameter after removing the mixed string

`Langlands.Endoscopy.CoTempered.MixedRetainedStatement` gives the ordinary parameter needed for the smaller inducing representation in [AGIKMS, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3). It is a consequence of the multisegment change for case (4c) of Lemma 7.2.3 and the standard parameter description. The multisegment change itself is an input.

Write $s=(t-d)/2$ and let $b$ represent the selected Weil class $\rho$. Assume that the original multisegment consists of the retained multisegment and the following terms, counted with multiplicity.

* There are $m-2$ copies of the singleton starting at $(d-1)/2$ on $b$.
* One more segment on $b$ starts at the same point and has length $s+1$.

Here $m$ is the original bottom multiplicity. The smaller pair is the one for the replacement with identity on the Weil labels. Assume the degree and Weil class comparisons on $b$, the segment formula with contragredience in the common field, and the original tempered and segment data `JacquetInduction.Original` in a fixed Weil family. The generic inputs are `MixedReplacementStatement`, `DirectSumLStatement` and `InitialWeilMatchStatement`.

There exists an ordinary parameter of the degree of the first smaller residual key with `MixedStandard.Coordinates` for the retained multisegment and the original tempered member. This includes the decomposition by the tempered parameter and the retained pairs, a shape in the specified Weil family, and the two block comparisons for every segment of length $j+1$ starting at $(d-1)/2$ on $b$ with $0\leq j\leq s$. Intermediate segments need not occur in the original multisegment.
