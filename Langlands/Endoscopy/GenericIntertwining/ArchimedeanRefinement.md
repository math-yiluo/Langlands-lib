# A Weyl step inside a real Levi subgroup

AGIKMS v3 §2.3, p. 42, identifies a factor’s coefficient with the coefficient in a smaller Levi subgroup. This module derives the quotient calculation for that comparison in the smooth real reductive model with the operator convention of §1.7. Fix an outer parabolic pair $P$ and two pairs $Q,S$ in its zero Levi $M_P$. Given a lift $w$ from $Q$ to $S$, `WeylLift.ambient` carries its representative into the ambient group. Its Levi map uses the canonical zero Levi identifications for the refinements. Its split map applies the inner split map and fixes the outer variable. This follows the decomposition of the split exponential in `ParabolicPair.coe_refinement_splitPartExp`, since the representative commutes with the outer split subgroup. `ambient_act` and `ambient_parameter` check the inducing representation and exponent.

`WeylLift.quotientEquiv` identifies the inner quotient

$$
(N_S\cap wN_Qw^{-1})\backslash N_S
$$

with the corresponding ambient quotient for the refinements. The map is induced by inclusion. To check injectivity, the proof intersects the refined source radical with $M_P$. In the product decomposition $y n$ with $y\in N_Q$ and $n\in N_P$, the Levi projection returns $y$, so an element of $M_P$ in this product lies in $N_Q$. This identifies the two relations on inner representatives. For surjectivity, decompose a target representative as $y n$ with $y\in N_S$ and $n\in N_P$. The quotient removes $y n y^{-1}$ since both $y$ and $w$ normalize $N_P$ and $N_P$ lies in the refined source radical.

This is a set equivalence. Transport of integration requires measurability and agreement of the measures. The calculation uses the zero Levi of the given parabolic pair and does not identify it with a larger disconnected Levi.
