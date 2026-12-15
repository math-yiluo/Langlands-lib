# Signs of squares in the real polar section

For a surjective covering homomorphism onto real GL₂ with central kernel of exponent dividing two, choose lifts $z$ of $-I$ and $d$ of $D=\operatorname{diag}(-1,1)$. For $e$ over $g$ with nonzero trace, `PolarSection.lift_square_sign` expresses the polar lift of $g^2$ as `polarSign z d g` times $e^2$. The factor is $d^2$ for negative determinant, $z^2$ for positive determinant and negative trace, and the identity otherwise.

This derives the signs from `KPArchPolarCorrection`. In the negative determinant case the correcting reflection $r$ is conjugate to $D$. Indeed $ru+uD$ intertwines them, and the trace and determinant equations give invertibility for $u=I$ when $r_{00}\ne 1$ and for the coordinate exchange when $r_{00}=1$. Lift the conjugation and use centrality of $d^2$. For positive determinant use $-I$ or $I$ directly as the correcting involution.
