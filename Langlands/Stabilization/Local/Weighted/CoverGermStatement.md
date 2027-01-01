# Forward comparison of unipotent Shalika germs

`CoverGermLaws` states the induction step of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.3.4 (i), pp. 350–351. The equality in fixed Haar coordinates is

$$
g^G_{M,\mathrm{unip}}(\iota^*_{M_\star,M}\delta)
   = \iota^*_{G_\star,G}\bigl(g^{G_\star}_{M_\star,\mathrm{unip}}(\delta)\bigr).
$$

A `GermRow` pairs a Levi in the target with its counterpart in the star group, including a covering chart, compatible Levi maps, the test transpose and representatives mapping to a prescribed ambient set $V$. Its `forward` includes the distribution on the image into the target chart. The two weighted rows `target` and `star` act on geometric distributions via the corresponding ambient inclusions. The star integral can vary with the representative, as the choice of special compact varies in III.3.3. `realized` is the span of the measured generators of `CoverWeightedLaws` with these rows and this choice of representatives.

The input filter $r$ specifies the limiting distributions in the star Levi. For III.3.4 the intended filter restricts to ambient-equisingular support near the identity. The comparison works for any filter on which the stated local hypotheses hold. The two expansions are assumed test by test, written with their maximal terms $g,s$ and proper terms indexed by one finite type. The latter use the same germs $k_i$ for every choice of special compact on the star side. The proper germ comparisons are the induction hypotheses. Membership in the realized spans is required eventually for the input and the proper star terms. With `ArthurTermsStatement`, normality, conjugation invariance and the chart cutoffs, the comparison of each integral is then available on the relevant span. The argument also applies to the variant with a common weight system whenever these hypotheses hold for those rows.

The map $P$ on unipotent distributions satisfies the forward restriction property of `CoverUnipotentLaws`. The target unipotent space is assumed finite dimensional and supported in the chart. These conditions let one pass from a test-dependent comparison to equality of distributions on a common neighborhood. Indeed, after transposing the character average on the top term, the two expansions have equal proper sums by the lower comparisons and III.3.3. Their remaining terms therefore agree on each test. The statement neither constructs the expansions nor proves independence of the star germs from the special compact.
