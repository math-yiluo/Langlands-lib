# Inclusion-exclusion on products of valuation shells

`Langlands.Global.IdealCount.valuationShell` proves `ValuationShellStatement`.
The coordinate weights $q_i^n(1-q_i)$ sum to one by the geometric series.
The finite product formula `hasSum_pi_mul` from `EulerIdealProfileProof`
therefore gives total shell mass one. Subtracting this family from the
weighted family for $H$ gives a summable family of total mass $m-1$.

For each valuation vector $b$, take every Boolean vector $s$ and use its
entries as integers zero or one. Use the box with exponents $b+s$ and
coefficient

$$d(b,s)=(H(b)-1)\prod_i(-1)^{s_i}.$$

The finite product of differences $\prod_i(f_i(b_i)-f_i(b_i+1))$ expands
into a sum over $s$ by `Fintype.prod_sum`. Taking $f_i(n)=q_i^n$ shows
that the signed box masses at fixed $b$ sum to $(H(b)-1)$ times the
shell mass. Taking $f_i(n)=1_{n\le y_i}$ shows that the boxes containing
$y$ contribute zero unless $b=y$, when they contribute $H(y)-1$.
Only the finitely many $b\le y$ can contribute any terms at $y$.

For the integral, summing the absolute values at fixed $b$ instead gives

$$|H(b)-1|\prod_i q_i^{b_i}(1+q_i).$$

Since $0\le q_i\le 1/2$, this is at most $3^{|W|}$ times the absolute
shell contribution. The nonnegative summability criterion on a product
now yields absolute summability on all pairs $(b,s)$. Thus summing first
over $s$ is valid for the signed series as well, giving mass $m-1$.
