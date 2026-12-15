# Mixed moments of paired oscillatory poles

`IsPoleFamily d` is an internal sufficient condition on the common
numerators of the paired poles in `KPRankTwoPoleKernel`. For each index
$i$, the function $d_i$ on the real line must be integrable, continuous
at zero, and have integrable Fourier transform. The numbers
$\|\widehat d_i\|_1$ must form a summable family. These conditions concern
the empty word only.

## Stability under a mixed word

Addition preserves the conditions by linearity of the Fourier integral
and the triangle inequality. Multiplying $d_i(s)$ by $c_i e^{ia_i s}$,
with $|c_i|=1$ and $a_i$ real, translates its Fourier transform by
$a_i/(2\pi)$ and multiplies it by $c_i$. Translation invariance of Lebesgue
measure preserves the individual Fourier norms even when the frequencies
depend on the index.

On a `UnitaryLine`, the two parameters have the form $a e^{i\omega s}$
and $b e^{-i\omega s}$ with $|a|=|b|=1$. Their product is constant, so
every integral power of the determinant acts by a unit scalar. Multiplication
by their trace is the sum of two phase multiplications. `IsPoleFamily.word_mul`
first inducts on the list of places and exponents, then on the nonnegative
trace exponent at the head of the list.

## Point contributions

Write $w_l(v_i(s))$ for the mixed word evaluated at the parameters on line
$i$. Applying the kernel limit to the new family gives

$$
\lim_{R\to\infty}\sum_i\int_{\mathbb R}w_l(v_i(s))d_i(s)K_R(s)\,ds
=\sum_i w_l(v_i(0))d_i(0).
$$

`IsPoleFamily.summable_word` gives summability on the right.
`IsPoleFamily.tendsto_sub_of_match` subtracts two such limits for possibly
different index sets. The difference tends to zero if the point sums agree
for the given word. Equality of those sums and the analytic hypotheses on
the original numerators remain inputs to the comparison.
