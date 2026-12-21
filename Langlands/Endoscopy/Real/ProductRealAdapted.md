# Changing the positive system of a signed Cartan formula

Kaletha–Mezo, arXiv:2605.06922v1, Corollary 4.4.5, p. 21, uses the
positive system determined by the differential of the genuine character.
The signed family `Frame.Family` uses the fixed system of its coordinate
frame. This module derives the comparison needed to use a formula of that
shape. It assumes the character formula and allows any nonzero scalar.

For positive systems $P,Q$ of the same compact Cartan, `adapt P Q ψ`
divides the base character $\psi$ by the product of the root characters
for $Q\setminus P$. The induced character on the $Q$-cover pulls back
to the original genuine character on the $P$-cover by the transfer map.
The Weyl denominator picks up $(-1)^{|Q\setminus P|}$, which is its own
inverse. Thus `rootQuotient_adapt` holds even with totalized division
at singular points. For `IsConnectedRealPoints` the real Weyl group
is finite, so the same sign factors out of the Weyl sum and multiplies
the scalar when passing from the $Q$ formula to the $P$ formula.

For a signed parameter $\lambda$, `Frame.adapt_exp` evaluates the adjusted
base on exponentials using $\rho_Q-\rho_P=\sum_{\alpha\in Q\setminus P}\alpha$.
This gives the exponential with functional $\lambda-\rho_Q$. A genuine
character on the $Q$-cover with differential $\lambda$ therefore yields
the same base character on the identity component. For `Frame.base_eq_adapt`,
decompose a Cartan point as a central factor times an element of this
component. The root shift is trivial on the central factor, where equality
of the characters on canonical central lifts supplies the missing equality.

`Frame.family_of_strong` applies this comparison to a signed chamber of a
discrete presentation and a given discrete series with regular character
function. Linear independence of the frame forms gives the classical coroot
table and regularity of the signed parameter. After changing positive
systems, `StrongFormula.occurs` gives the required nonzero coefficient.
`Frame.family_of_strong_connected` drops the central character hypothesis
when the Cartan itself is connected. Both implications give membership
for one representation. Neither asserts exhaustion of a packet.
