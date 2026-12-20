# Proof of the epsilon product for dual Weil–Deligne pairs

`weilDeligneProduct` proves `WeilDeligneProductStatement`. The proof
separates the underlying Weil class from the quotient on which
monodromy contributes to the epsilon factor.

For the Weil class $x$, `reflected_weil_product` applies
`contragredientProduct` to the virtual twist $x(s-1/2)$. Its dual is
$x^\vee(1/2-s)$. Applying the half twist in each Langlands constant
therefore gives the Deligne values at $s$ and $1-s$. The twist does
not change the determinant at the chosen lift of $-1$ by
`determinant_virtualTwist_neg_one`.

For the monodromy quotient, write $a$ for geometric Frobenius acting on
$A^I/(\ker N)^I$ and $b$ for the action of its inverse. With
$t=q_E^{-1}$, the quotient pairing in `quotientDualEquiv_conj`
identifies Frobenius on the dual quotient with the transpose of
$t^{-1}b$. Write $z=q_E^{-s}$. The reflected spectral parameter is
$t z^{-1}$, so the two scaled negative Frobenius operators identify
with $-za$ and the transpose of $-z^{-1}b$. Their determinants multiply
to one by invariance under conjugation and transpose and $ab=1$
(`det_scaled_pair`). This proves `quotientValue_mul_dual` without dividing
by an Euler polynomial, including at its zeros.

Finally `conditionalEpsilonValue_eq_of_equiv` transports the second
factor from $B$ to $A^\vee$. Expanding the two epsilon values cancels
the quotient factors. The underlying class of the dual pair is the
continuous dual class by `continuousDual_ofRepresentation`, so the Weil
calculation gives the required determinant. This supplies the product
used at $s=1/2$ in AGIKMS, Appendix A.6, proof of Lemma A.6.1.
