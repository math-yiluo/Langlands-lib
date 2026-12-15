# Two oscillatory numerators with a common value at zero

The paired pole calculation for a truncated trace can involve distinct
numerators $d_i$ and $e_i$ in the two oscillatory terms. This module
extends `KPRankTwoPoleWord` to that situation. Its internal normalization is

$$
P_R(d,e)(s) = \frac{e^{2\pi iRs}d(s)-e^{-2\pi iRs}e(s)}{2\pi i s}.
$$

`pairedPole` uses the Lean convention of zero for division by zero.
All identities involving this quotient under an integral are used away from
the null singleton $\{0\}$.

Take $G(s)=e^{-\pi s^2}$ and define `poleRemainder` by

$$
D f(s) = \frac{f(s)-f(0)G(s)}{2\pi i s}.
$$

Suppose $d_i(0)=e_i(0)=c_i$ with $\sum_i |c_i|<\infty$. Suppose also
that $D d_i$ and $D e_i$ are integrable with summable $L^1$ norms.
For unitary parameter lines $v_i$ and each mixed word $w$,
`tendsto_tsum_pairedPole` proves

$$
\lim_{R\to\infty}\sum_i\int_{\mathbb R} w(v_i(s))P_R(d_i,e_i)(s)\,ds
=\sum_i w(v_i(0))c_i.
$$

The proof uses the self-duality of the Gaussian to establish `IsPoleFamily`
for the functions $c_i G$. For $R\ge 0$, expanding the numerator gives
the integral of the word times $c_i G K_R$ plus the Fourier transform
of the word times $D d_i$ at $-R$, minus that of the word times $D e_i$
at $R$. Integrability follows from the uniform word bound, boundedness
of the kernel for fixed cutoff, and the hypotheses on the remainders.
The Fourier norm bound for the Gaussian family controls the first series,
while `KPRankTwoLineFourier` controls the other two by their $L^1$ norms.
This justifies summation of the three terms. The first series tends to the
stated point sum by `IsPoleFamily.tendsto_word`. The two series at escaping
frequencies tend to zero by `lineFourierSum_tendsto`.
