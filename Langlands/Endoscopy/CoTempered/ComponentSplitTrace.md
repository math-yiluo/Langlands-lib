# Detecting a common outside sign on stable summands

The twisted trace test for an irreducible restriction extends to certain
reducible restrictions. In the setting of AGIKMS, Appendix B.3, this
provides a test at the given induced representation itself.

Let $K$ be an index-two subgroup of $G$, with outside involution
$\epsilon$. In the locally compact, totally disconnected setting of
`ComponentFamily.TraceAgreement`, assume also that $K$ is sigma compact.
Suppose the full target $\rho$ splits as a finite sum of $\tau_i$ whose
restrictions to $K$ are irreducible and pairwise inequivalent. Let
$e\colon \sigma|_K\to\rho|_K$ be any connected isomorphism. Assume both
restrictions are admissible and their twisted distributions, with the
respective outside operators inserted, satisfy

$$
 \Theta_{\sigma,\sigma(\epsilon)}=t\,\Theta_{\rho,\rho(\epsilon)} .
$$

Then `outside_of_split_trace` gives
$e\sigma(\epsilon)=t\rho(\epsilon)e$. For a character $\chi$ trivial
on $K$ with $t=\chi(\epsilon)$, `equivOfSplitTrace` extends that same
linear map to a full equivalence from $\sigma$ to $\chi\otimes\rho$.

To prove this, restrict the inclusions and projections of the splitting.
Admissibility passes to each part, and sigma compactness implies countable
dimension by irreducibility and smoothness. Thus `scalar_on_part` applies
to the connected endomorphism
$\rho(\epsilon)e\sigma(\epsilon)e^{-1}$. Write $c_i$ for its scalar on
the $i$th part. Since the inclusions are full-group maps, the transported
outside action there is $c_i\tau_i(\epsilon)$.

Transport the first distribution by $e$ and resolve both traces into
diagonal terms by `twistedDistribution_eq_sum_diagonal`. The resulting
linear combination of the twisted characters of $\tau_i|_K$ has
coefficients $c_i-t$. Conjugation by $\epsilon$ has square one, and each
$\tau_i(\epsilon)$ is an invertible intertwiner for that conjugation.
Hence `twistedDistribution_linearIndependent_of_iterate` forces every
$c_i=t$. Summing over the splitting proves the assertion. The hypothesis
on the restrictions excludes exchanged pairs, for which diagonal traces
alone would lose the maps between the two supports.
