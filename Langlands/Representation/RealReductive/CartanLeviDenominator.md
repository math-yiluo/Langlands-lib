# Comparison of signed Weyl denominators

`signedWeylDenominator_levi_reduction` gives the scalar comparison in Wallach, *Real Reductive Groups I* (1988), §7.4.8–7.4.10, pp. 248–250, with explicit coordinates on the two ρ-covers. Write $h=t\exp Y$, let $z,w$ be the cover coordinates over $h,t$, and put $D=J(h^{-1})$. For an adapted positive system and a root-regular $h$, the identity is
$$
\epsilon_G(h)\Delta_G(h,z)\frac{e^{\rho(Y)}}{D}
=\frac{z e^{-\rho(Y)}}{w}\epsilon_L(t)\Delta_L(t,w).
$$

The proof uses `realRootSign_mul_weylDenominator` to absorb the real-root sign into individual factors. For the positive nonimaginary roots, conjugation preserves positivity because evaluation at the parabolic regular element has positive real part, which is unchanged by conjugation. The fixed roots are real, so their signed factors are already norms. The remaining factors occur in conjugate pairs with product equal to the product of their norms. The finite product argument removes one orbit of conjugation at each step.

Each imaginary root vanishes on the split part, where its values are both real and purely imaginary. The adjoint action of the split exponential therefore fixes its root space. The root character at $h$ agrees with its value at $t$, and `fullLeviCartanRootCharacter_eq` identifies that value with the Levi character. Restricting the positive imaginary roots gives exactly the Levi positive system. None of these roots is real in either system.

Finally `nilradicalLangJacobian_inv_eq_prod` identifies the nonimaginary product with $D e^{-2\rho(Y)}$. Injectivity of the Lang differential gives $D>0$, so cancellation yields the asserted comparison.
