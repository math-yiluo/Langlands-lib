# Uniqueness from integrals of matrix traces

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7, motivate the problem of
recovering coefficients from integrated trace identities. This module
gives an internal uniqueness argument for test actions of uniformly
bounded finite dimension. In particular the dimension may vary with
the spectral label.

Let $X$ be standard Borel with measure $\mu$. For `MatrixTests` $D$
write $n(x)$ for the matrix size and $\theta_f(x)$ for the ordinary
trace of the test $f$. `Carrier` assumes a measurable conull set $s$
covered by a map from a second countable parameter space. On $s$ the
sizes are positive, the matrix actions are surjective and distinct
labels have distinct action kernels. The traces are closed under
complex conjugation, measurable and individually essentially bounded,
with continuous pullbacks to the parameter space.

`Carrier.unique` assumes $n(x)\le N$ almost everywhere. If the two
coefficients $a,b$ have integrable products with every test trace and
\[
    \int_X a(x)\theta_f(x)\,d\mu(x)
      =\int_X b(x)\theta_f(x)\,d\mu(x)
\]
for all tests, then $a=b$ almost everywhere. The proof needs no
integrability of either coefficient by itself.

## Proof by decreasing dimension

Take the difference $c=a-b$. Suppose $c$ is already zero almost
everywhere at sizes greater than $k>0$. Fix an alternating trace
$u$ with $k^2$ middle arguments as in `MatrixTraces`. For each
$p$ in `factors k`, the product $p u$ agrees with a single test
trace at sizes at most $k$. Thus $c u p$ agrees almost everywhere
with $c$ times that trace, including at the larger sizes. It is
integrable and has integral zero.

The factor space contains the constant one and is stable under
multiplication by every test trace. `Carrier.scalar` realizes the
real part of each trace as a scalar on this space, using closure
under conjugation. These real parts separate the labels on $s$
by the trace pairing and the kernel hypothesis. `Carrier.separation`
therefore supplies the generators for localization on the factor
space. Applying test localization gives $c u=0$ almost everywhere
for the chosen $u$.

At every label of size $k$ in $s$ some such $u$ has value one by
the matrix unit construction. Each $u$ is a single test trace, so
its nonzero locus pulls back to an open set. `detectors` takes a
countable subcover of the parameters over these labels. The union of
the exceptional null sets is now null, proving the descent step.
`unique_zero` iterates down to size one. No measurability assumption
on the size strata is used. Realizing this criterion for an ordinary
spectral family requires the indicated matrix actions and carrier data.
