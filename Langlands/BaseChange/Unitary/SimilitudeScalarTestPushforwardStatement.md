# Haar pushforward of compactly supported tests

`HaarTestPushforwardExists f μ ν` concerns an open surjective continuous
homomorphism between locally compact, second-countable Hausdorff abelian
groups with Haar measures \(\mu\) and \(\nu\). It asserts that there exists
a surjective map on compactly supported continuous complex tests such that
\[
\int_B (P h)(y)q(y)\,d\nu(y)
=\int_A h(x)q(f(x))\,d\mu(x)
\]
for every compactly supported continuous test \(h\) and every continuous
complex weight \(q\) on the target.

The statement specializes the closed-subgroup Weil formula to the kernel
of \(f\). The left cosets identify with the target group, where Haar
uniqueness compares the transported quotient measure with \(\nu\).
Compact fibre normalization gives surjectivity.
See [compatible quotient measures](../../Analysis/Local/QuotientMeasureExistenceStatement.md)
and [compact fibre normalization](../../Analysis/Local/QuotientPositiveLifting.md).
