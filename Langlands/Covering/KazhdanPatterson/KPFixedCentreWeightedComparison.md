# Weighted comparison with the local targets

The final argument of `HasWeightedComparison` fixes the matching condition at infinity throughout both identities. `exists_weightedComparisonOfKind` allows either pointwise or orbital matching, with `exists_weightedComparison` giving the default pointwise case.

Fix a finite set $Y$ of finite places. Write $\rho_v$ for the covered target
of the ordinary source component $\pi^0_v$ and $\pi_{j,v}$ for the covered
model of a summand $j$ of the full central sector $X$. For tests $f_v$ on
the twisted local covers let $q_0$ and $q_j$ be the products over $Y$ of
their character distributions for $\rho_v$ and $\pi_{j,v}$ respectively.

`KPTraceCoverData.HasWeightedComparison` imposes two identities for every
matching tensor with product cuts and power trace realizations on $Y$. The
averaged factors are fixed outside $Y$ on both sides, including at infinity.
Both central measures for the cuts are prescribed. Write $a=\prod_{v\in Y} a_v$
and $b=\prod_{v\in Y} b_v$ for the ordinary and covered multipliers in the
power trace identities, with each $b_v$ nonzero. If $A_R$ denotes the
compression of the ordinary cut to the source, the formulas are

$$
\operatorname{tr} A_R = q_0\,a z, \qquad
\sum_{j\in X\,\colon\, j\text{ lifts outside }Y} q_j\,d_j
= q_0\frac{a z}{b}.
$$

The sum uses `HasSum` on the entire sector with zero terms for the excluded
indices. In particular there is no ellipticity condition on the summands
at the selected places.

`exists_weightedComparisonOfKind` gives common coefficients $z$ and $d$ under
the hypotheses of `exists_powerCompressionOfKind`, the ordinary central Haar
measure hypotheses, and the specified admissible models with
`IsFixedCentreTarget` for the source. It also gives `HasKPSourceFactor`
with the same $z$. First apply `exists_powerCompressionOfKind` for $d$ and
`kpSourceAction.exists_factor` for $z$. From `RealizesPowerTraces` extract
the ordinary compact local factors. Their traces in $\pi^0_v$ equal the
traces of $f_v$ in $\rho_v$ multiplied by $a_v$, by the character lift in
`IsFixedCentreTarget`. Multiplying and using the ordinary factorization
proves the first formula. Substitution into the selected sum of
`HasPowerCompression` yields the second. These formulas alone give no
nonvanishing assertion and no equality between the various coefficients.
