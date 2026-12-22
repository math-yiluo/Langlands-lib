# The exponent from the two discriminants

`Langlands.Ngo.OrdinaryResultantStatement` specializes the divisor identity of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10.3, p. 21, to the parameters of Theorem 1.11.1. It spells out the integer calculation behind §1.11.3 on p. 22.

For an `OrdinaryPair`, `geometricParameter` pulls the integral parameter to the disc over the algebraic closure of the finite residue field. `ToralTwist.discDiscriminant` pulls the coordinate on the discriminant line back along the given section and the twisted discriminant map. Write $D,E$ for these power series on the ambient and endoscopic sides, respectively. `OrdinaryPair.exponent` is the natural number $(\operatorname{ord}D-\operatorname{ord}E)/2$, using natural subtraction and division.

The proposition asserts existence of a frame on the geometric disc and of a complementary half $T$. In every such frame and for every such $T$ let $R$ be the complementary product of §1.10.2 evaluated at the parameter, as in `OrdinaryPair.resultant`. The assertion includes nonvanishing of $D,E,R$ and the equalities

\[
 D=E(-1)^{\#T}R^2,\qquad
 \operatorname{ord}D=\operatorname{ord}E+2\operatorname{ord}R,\qquad
 \operatorname{ord}R=\texttt{exponent}.
\]

Thus the natural operations are exact and the order is independent of the frame and of $T$. The unit sign in the first equality comes from pairing the two opposite roots in each complementary pair. It disappears in the divisor identity. This file states the result without proving it.
