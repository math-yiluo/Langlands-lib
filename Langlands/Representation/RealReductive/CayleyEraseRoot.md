# Deleting a root from a relative family

`eraseRoot` omits one index $i$ of a relative family $F$, retaining the
Cartan, the series vector and the remaining triples in order. The roots
that vanish on the new common split kernel are precisely those that
vanish on the old one and on the deleted coroot $H_i$. Indeed, $H_i$
belongs to the new kernel, and for $Z$ in that kernel the vector
$Z-\frac12\operatorname{Re}\alpha_i(Z)H_i$ lies in the old one. This uses
$\operatorname{Re}\alpha_i(H_i)=2$ and `root_coroot_eq_zero` for distinct
indices. The coverage property therefore restricts to the smaller family,
since neither $\alpha_i$ nor its negative can vanish on $H_i$.

`relativeParitySign_eraseRoot` shows that the parity scalar of each
remaining root $\alpha_k$ is unchanged. Its exponent uses the number of
negative coroot roots for $H_k$ that vanish on the common split kernel,
divided by four with natural division. To compare the counts, choose a
coroot coarsening of the original family. The original scalar is the one
for the full inner family by `innerFamily_corootParitySign`.
`ncard_negative_eraseRoot` uses extension along `partialLeviProjection`
and restriction along `partialLeviCartanInclusion` to identify the new
count with the inner count restricted to roots vanishing on $H_i$.
The two maps are inverse on these sets and preserve evaluation on both
coroots.

For the inner family `nonzero_of_mixed` excludes singularity for every
discarded root. Hence `eight_dvd_negativeCorootRoots_off_line` makes the
discarded count a multiple of eight, so the exponent changes by an even
integer. This proves the parity identity and transports the original
eigenvector witnesses to the shorter family in `hasRelativeParity_eraseRoot`.
