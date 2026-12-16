# Cancellation of scales in an endoscopic sum

`Langlands.Endoscopy.Weighted.endoscopicCancellation` proves
`EndoscopicCancellationStatement` from [IntegralNormalization](IntegralNormalization.md).
Let $S$ be finite, $k_s$ complex coefficients, $A$ a nonzero real number and
$B_s$ real numbers. The equivalence

$$
 A J = \sum_{s\in S} k_s (B_s T_s)
 \quad\Longleftrightarrow\quad
 J = \sum_{s\in S} k_s T_s
$$

holds for every $J\in\mathbb C$ and $T:S\to\mathbb C$ exactly when
$B_s=A$ for each $s$ with $k_s\ne 0$.

**Necessity.** Fix such an $s$. Take $T$ to be the indicator of $\{s\}$
and $J=k_s$. The unscaled equation holds, so the scaled one gives
$A k_s=k_s B_s$. Commute the factors and cancel $k_s$ in $\mathbb C$.
Injectivity of the real embedding gives $B_s=A$. This use of a separate
indicator for each index explains why the quantifier over all $T$ matters.
For instance, taking $J=0$ and $T=0$ alone gives no constraint on the scales.

**Sufficiency.** Distribute $A$ over the unscaled sum with `Finset.mul_sum`.
For each $s$, compare $k_s(B_s T_s)$ with $A(k_s T_s)$. Both vanish if
$k_s=0$. Otherwise substitute $B_s=A$ and commute the two outer factors.
Thus the scaled equation is $AJ=A\sum_s k_s T_s$. Cancel the nonzero
complex image of $A$ in one direction and multiply by it in the other.
This also covers the empty sum and allows arbitrary scales at zero coefficients.

The form of the sum comes from C. Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, §16.1, Definition 16.5 and Theorem 16.6,
equation (16.1.1), p. 152 (`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
Absorb the common factor outside that sum into each coefficient $k_s$ and
take $T_s$ to be the corresponding stable orbital integral. The criterion
is a finite algebraic calculation. Applying it to a change of measures
requires establishing the multipliers for $J$ and for each recursively
defined stable term, with the coefficients held fixed.
