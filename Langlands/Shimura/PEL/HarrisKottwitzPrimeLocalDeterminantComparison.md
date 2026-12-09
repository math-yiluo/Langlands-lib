# The determinant condition on unit multiples of the prime-local basis

Kottwitz's determinant condition sets the polynomial
\(\det(\sum_k X_k i(\alpha_k)\mid\operatorname{Lie}(B))\) equal to the
prescribed determinant polynomial after mapping its coefficients to the
structure sheaf. [R. Kottwitz, *Points on some Shimura varieties over finite fields*, §5, pp. 389–390](https://doi.org/10.1090/S0894-0347-1992-1124982-1)

Suppose that an abelian scheme has an actual endomorphism action and a
prime-local order action. For each member of the chosen prime-local
basis, suppose that an actual endomorphism in the first action maps to a
unit multiple of the corresponding endomorphism in the second action
after prime-to-\(p\) localization. `rescaledOrderDeterminant` substitutes
these same unit multiples of the indexed variables in the prescribed
polynomial.

The theorem `determinantCondition_iff_rescaledOrderDeterminant` compares
the determinant conditions on all free Lie charts and all smaller opens.
The map on Lie modules sends the equality of localized endomorphisms to
an equality on sections with the restricted unit scalar. In a finite
basis of those sections, multilinearity of the determinant gives the
variable substitution. Its injectivity follows from the units, which
stay invertible in every ring of sections. Under the unit-multiple
hypothesis the equivalence holds over
\(\operatorname{Spec}(\mathcal O_K\otimes_{\mathbb Z}\mathbb Z_{(p)})\).
The prime-local datum uses the reflex coefficients transported to \(K\).
