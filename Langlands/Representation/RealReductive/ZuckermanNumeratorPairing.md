# Pairing a compact numerator with a partition function

For an abelian group of weights, `numeratorPairing f x` is the complex linear
functional on its complex group algebra taking a monomial of weight $\mu$ to
$f(\mu+x)$ for an integer valued function $f$. It is defined by linear
combination on the finitely supported coefficients.

Multiplication by $1-e^{-a}$ before evaluating a monomial replaces its value
by the difference of the values at $\mu$ and $\mu-a$. Induction on the
finite set $C$ of denominator factors therefore gives `rootDifferences C f`.
Linearity extends this to the character of a weight basis. If the denominator
times this character equals $\sum_s \epsilon_s e^{\eta_s-r}$, evaluating
both sides at the shift $r-y$ and using injectivity of the integer cast gives

$$
\sum_i (D_C f)(\beta_i+r-y)=\sum_s \epsilon_s f(\eta_s-y),
$$

where $\beta_i$ are the basis weights and $D_C$ denotes the difference
operator. The orbit expansion is a hypothesis of `sum_rootDifferences_of_orbit`.

The theorem `multiplicity_eq_orbit_sum` specializes to the compact positive
roots $C$, their half sum $r$, the shift $y=\lambda+\rho_P-r$, and the count
of partitions into noncompact positive roots. Combined with the compact root
cancellation this gives the signed orbit sum for the compact intertwiner
dimension. It assumes concentration in degree $|C|$ for the relative Hom
cohomology and the stated formal character identity indexed by the compact
Weyl group.
