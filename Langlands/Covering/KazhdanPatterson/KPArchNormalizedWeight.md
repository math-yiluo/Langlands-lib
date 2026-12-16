# Determinant normalization of complex triangular transfer

Write $I(a,F)$ for the product integral of `KPArchTriangularIntegral` in
size $k$. In `Langlands.KazhdanPatterson.KPArchRadial`, `abelIntegral` and
`normalizedWeight` are given by
\[
 A(a,F)=\left|\prod_i a_i\right|^{-(k-1)} I(a,F),\qquad
 W_n(T)=\frac{\mathrm{radialWeight}(n,T)}{|\det T|^{(k-1)(n-1)}}.
\]
Absolute values here are ordinary complex norms. Subtractions in exponents
use natural numbers. For positive $n$, $W_n$ is positive and smooth on
invertible matrices, invariant under inversion and under left and right
unitary multiplication. Smoothness is stated for parametrizations whose
entries are smooth at the point in question.

`abelIntegral_pow` assumes $n>0$, all $a_i\ne0$, and continuous compactly
supported complex functions $F,G$ on matrices. Suppose that for each
strictly increasing positive tuple $x$ and each pair of matrices $T,S$
with squared singular values $x,x^n$ respectively, $F(T)=W_n(T)G(S)$.
Then $A(a,F)=A(a^n,G)$, with entrywise powers.

The normalization is derived from the inversion law for divided differences.
Reversing the powers in the geometric sum gives
$Q_n(u^{-1},v^{-1})(uv)^{n-1}=Q_n(u,v)$ for positive inputs. Each $x_i$
occurs $k-1$ times among the pairs, as seen by interchanging products and
combining the indices on either side of $i$. Their product over all indices
is $|\det T|^2$ by the Gram determinant. The reciprocal rule from
`KPArchSingularInversion` now gives inversion invariance, and unitary
invariance follows from the same spectral description. Positivity and
smoothness use `KPArchRadialWeight` and nonvanishing of the determinant.

For the integral comparison multiply $F$ by the denominator of $W_n$ and
apply `triangularIntegral_pow_of_compact`. The multiplier is constant on
triangular matrices with diagonal $a$. It cancels against the difference
in determinant powers between $a$ and $a^n$.
