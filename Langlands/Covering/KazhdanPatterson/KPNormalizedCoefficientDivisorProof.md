# Normalized intertwining coefficients on root divisors

`kpNormalizedCoefficientDivisor` proves `KPNormalizedCoefficientDivisorStatement`.
For each positive root $\alpha=(i,j)$ and each point $\nu$ of the strip on
the divisor $\chi_\alpha\|\cdot\|^{n(\nu_i-\nu_j)}=1$, the coefficients for
$w$ and $w s_\alpha$ satisfy
$$
\|t\|^{w\nu}h_1(\nu)=\|t\|^{w s_\alpha\nu}h_2(\nu).
$$

The proof applies `kpNormalizedCoefficientDivisorStatement_of_operators`.
By `kpNormalizedIntertwiningExistence` one can choose a single normalized
operator family for the given measure. The reduction uses
`IsKPNormalizedIntertwiningFamily.heightCharacter_mul_eq` twice to express
the two sides as evaluations of that family on the same flat section.
On the divisor, `kpNormalizedIntertwiningDivisor` identifies the two operator
values on this section, giving the equality.
