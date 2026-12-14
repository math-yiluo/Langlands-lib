# Recovering the compact Cartan trace from the Blattner spectrum

`blattnerCartanTrace` deduces the discrete series character formula from the Blattner spectrum. It applies `BlattnerTrace.assemble` to `compactCartanTraceDistribution`, which compares the regular trace with the alternating sum of highest-space dimensions after testing. The normalization is that of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 436–438, Theorem 12.7(a), (12.20) and Lemma 12.8. The partition expansion follows the calculation of Wallach, *Real Reductive Groups I* (1988), §8.7.2, pp. 323–325, (1)–(8). The argument below runs the calculation from multiplicities to the regular trace.

## Extending the coefficients

Write $P$ for the positive roots selected by $\lambda$, $C$ for the compact positive roots and $N=P\setminus C$. Put $\rho_N=\rho_P-\rho_C$ and $B=\lambda+\rho_N$. The spectral hypothesis supplies both the action and the integral signs on the compact Weyl group. The representative formulas imply the action and multiplication laws. In particular every sign is an integer unit, hence unchanged by inversion.

Use the expression

$$
m(\nu)=\sum_s \det(s)\,Q_N\big(s(\nu+\rho_C)-B\big)
$$

on all forms. Here $Q_N$ counts multisets in $N$ of the indicated sum. The given formula identifies $m$ with the highest-space dimension on the dominant integral weights. Right multiplication of the summation index by the inverse Weyl element proves shifted alternation.

To check the support condition, $b=B-\rho_C$ is dominant integral by the lowest weight dominance result. If the partition argument $\beta$ contributes, it is a sum of roots and is analytically integral. Then

$$
\nu=s^{-1}\beta + b - \big((b+\rho_C)-s^{-1}(b+\rho_C)\big).
$$

The parenthesis is a sum of compact positive roots by `exists_compactWeylDifference`. Conjugation preserves analytic integrality, proving the support assertion. Separately, `integral_shift` proves integrality of $s\lambda-\rho_P$ by transporting $\lambda-\rho_P$ and adding $\rho_{sP}-\rho_P$, a sum of roots in $sP\setminus P$.

## Cancellation on the exponential slice

Write $D_A(X)=\prod_{\alpha\in A}(1-e^{-\alpha(X)})$ and let $f$ be smooth with compact support over the regular set. Apply the compact character comparison with test $fD_N$. For each $s$, `expansion_one` changes variables by the bijection

$$
\nu\longmapsto\beta=s(\nu+\rho_C)-B.
$$

Take the invertible substitution $T$ for which $(s^{-1}\alpha)(X)=\alpha(TX)$. The noncompact denominator identity gives

$$
\prod_{\alpha\in N}(1-e^{\alpha(TX)})
=(-1)^q e^{\rho_N(X)+\rho_N(TX)}D_N(X).
$$

Multiplying this identity by $(-1)^q e^{(s^{-1}\lambda-\rho_P)(X)}e^{\beta(TX)}$ gives $D_N(X)e^{\nu(X)}$. Thus `positivePartitionCancellation` applies to the test $(-1)^q f(X)e^{(s^{-1}\lambda-\rho_P)(X)}$. The roots are imaginary and a positive chamber direction lifts along $T$. This proves absolute summability and evaluates the sum for $s$ at once.

In `slice_formula`, summing over the finite Weyl group and reindexing by inversion yields the integral against $f$ of the signed character numerator. The compact trace comparison evaluates the same sum as the integral against $f$ of $\Theta(\exp X)D_C(X)D_N(X)$. The two continuous functions on the regular open set therefore agree there. In detail, `unique_tests` tests their difference with real smooth functions, obtains almost everywhere vanishing by the fundamental lemma for smooth tests, and uses positivity of Haar measure on open sets. This avoids pointwise convergence of the original series.

## Passage to the subgroup

The zero group equals the full connected group in this setting, so the regular character pulls back continuously over the regular slice. In `descent`, choose continuous characters for the integral forms $s\lambda-\rho_P$ and for the negative roots. The latter act by the required scalars on the root spaces by exponentiation of the bracket equation. Surjectivity of the compact Cartan exponential transports the slice identity to every regular element of the compact Cartan subgroup.
