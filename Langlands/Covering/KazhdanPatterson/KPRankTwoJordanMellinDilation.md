# Dilation of the twisted Jordan integral

This is a change of variables for `jordanTwistedMellin` from
`KPRankTwoJordanShiftLimit`. Write $M_r(g)$ for the integral against
$|u|\chi(u)\,d^\times u$ on $\log|u|\ge -2r$.
`jordanMellinFactor` is the nonvanishing multiplicative weight
$|t|\chi(t)$. Haar invariance under $u\mapsto tu$ gives the exact identity

$$
|t|\chi(t) M_r\bigl(g(t\,\cdot)\bigr) = M_{r-\log|t|/2}(g).
$$

For a continuous compactly supported adèlic test, assume that $\chi$ is
continuous and unitary, trivial on principal idèles and the split real
subgroup, and nontrivial on the norm-one idèles. Then
$M_{r+c}(g)-M_r(g)\to 0$ for every fixed $c$ as $r\to+\infty$.
The proof applies `tendsto_jordanTwistedIntegral_sub` with a singleton
parameter space, Dirac measure, and constant shifts $-2c$ and $0$.
Fubini reduces both integrals to the displayed cutoffs. Combining the two
identities gives the asymptotic dilation law even without convergence of
$M_r(g)$ itself.
