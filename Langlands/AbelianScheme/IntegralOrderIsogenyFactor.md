# Integer multiples from integral elements

Let \(O\) be a ring finite as a \(\mathbb Z\)-module, and fix \(b\in O\).
The theorem `exists_mul_sub_int_annihilated` gives \(m\in\mathbb Z\setminus\{0\}\)
and \(c\in O\) such that \((cb-m)b^k=0\) for some \(k\geq 0\).
It takes a monic annihilating polynomial \(P\) from `IsIntegral.of_finite` and
removes the largest power of \(X\) dividing \(P\). If the remaining factor is
\(Q\), it writes \(Q=X\,\mathrm{divX}(Q)+Q(0)\) and evaluates at \(b\).
This gives \(c=\mathrm{divX}(Q)(b)\) and \(m=-Q(0)\).

The definition `integralOrderIsogenyMultiplier` takes the absolute value of a
chosen scalar \(m\). The theorem `integralOrderIsogenyMultiplier_factor`
transfers the annihilator relation along a ring homomorphism \(\rho\). When
right multiplication by \(\rho(b)\) is injective, successive cancellation gives
\(\rho(c)\rho(b)=m\). Absorbing the sign in \(c\) gives the factorization of
\(|m|\). The multiplier and the factor depend only on \(O\) and \(b\).

The theorem `finrank_le_integralOrderIsogenyMultiplier` applies this
factorization over an algebraically closed field. Right multiplication by an
isogeny of abelian schemes means precomposition by that isogeny, so it is
injective by `IsogenyActionDescent.hom_ext`. The composite is multiplication
by \(n=|m|\). Its surjectivity
implies that the second factor is surjective, hence an isogeny. Multiplicativity
of finite-flat ranks and positivity of the second factor's rank bound the first
factor's rank by \(n^{2g}\) in dimension \(g\). The rank of multiplication by
\(n\) follows from the symmetric multiplication formula and the polarized
finite-flat rank formula over an algebraically closed field.
