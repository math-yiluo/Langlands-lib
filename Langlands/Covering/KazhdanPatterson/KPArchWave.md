# The modulus of a pair of height waves

For the rank-two local height $H$ of `KPArchRadial`, define `wave` and `wavePair` by
$$ W(g)=\exp((1/2-2\pi i s)dH(g)),\qquad
\Phi_h(g)=\overline{W(g)}W(gh). $$
Here $s,d$ are real. The height is smooth since the determinant is nonzero and the squared length of the last row is positive. Writing the pair as one exponential in the two real heights proves its smoothness.

Left multiplication by an upper unipotent preserves the determinant and the last row. A diagonal matrix $a$ scales the determinant by $a_0a_1$ and the last row by $a_1$. Thus it shifts the height by $\log(\|a_0\|/\|a_1\|)$. In the product the two imaginary contributions to the shift cancel. The pair is multiplied by
$$ \exp(d\log(\|a_0\|/\|a_1\|)). $$
For real matrices and $d=1$, `wavePair_real` identifies the result with `RealPrincipalSeriesDuality.IsModulusEquivariant` on positive diagonal matrices by evaluating the two exponents. For complex matrices and $d=2$, `wavePair_complex` proves membership in the principal series used by `ComplexKIntegralInvariance`. Combining the two powers of the squared modulus at each diagonal position gives exponents $1$ and $-1$. These computations specialize the hypotheses of the compact integration formulas to the height sections.
