# Recursive invariant distributions and shifted summation

In Arthur, *A stable trace formula I*, §10, pp. 141–142, (10.14) adds the proper elliptic terms and the quasisplit term, and (10.15) specifies the result in the quasisplit case. The radius shift is the additive shift on p. 101. This module implements that recursion on `InvariantInduction.Site` and isolates the summation issue in Proposition 10.5.

## Distributions

In a `Diagram` the sites carry `InvariantTuple` on the level tests. Every proper elliptic class unramified outside the level has a link to the corresponding auxiliary site. All links preserve the set of places and decrease the induction rank by `Link.decrease`. The source and auxiliary groups need not have identical test domains.

Write $r=\mathrm{none}$ for the full form and $r=\mathrm{some}(t)$ for a radius form. The ordinary inputs are respectively `full` and `atRadius t`. The operation `move` leaves the full index unchanged and adds the link shift $\delta_c$ to the radius. The recursion subtracts

$$
P_r(x) = \sum_c \iota(G,c)\,R^c_{\operatorname{move}(c,r)}(x^c)
$$

from the ordinary $I_r(x)$ to define the residual $R_r(x)$. Here $x^c$ is `Link.representative` and $R^c$ is the residual at the auxiliary site. On quasisplit groups `stable` denotes this subtraction. The endoscopic form is $P_r+\epsilon(G)R_r$ with $\epsilon(G)=1$ for quasisplit groups and zero otherwise. The proper sum uses `Setting.iota` once per class, with no further factor on the principal term.

`transferred_match` identifies each chosen proper evaluation with that of a matching tensor using `Link.Rows` and the lower residual's vanishing on the unstable space. The recursion alone does not establish this stability. In particular `endoscopic_quasi` is the defining identity (10.15).

## Change of summation range

We extend the recursion to all real radii to account for the range of each change of variables. The ordinary input vanishes at negative radii. Induction on the rank proves `hasSum_residual` over the entire real line using `InvariantTuple.hasSum_atRadius`, the translation equivalence on the real line, and finite summation over proper classes. The proper and endoscopic forms satisfy the analogous identities.

On passing to $t\ge 0$ the proper sum loses

$$
C(x)=\sum_c \iota(G,c)\sum_{s<\delta_c} R^c_s(x^c).
$$

This is `correction`. Applying `InvariantRadius.shifted_sub` separately at each auxiliary site proves `hasSum_proper_sub`. Subtraction from the ordinary nonnegative sum proves `hasSum_residual_add`, with total $R_{\mathrm{none}}(x)+C(x)$. By uniqueness of sums, `hasSum_stable_iff` and `hasSum_endoscopic_iff` characterize exactly when the desired nonnegative sums agree with their full forms. The quasisplit endoscopic equality is automatic. The quasisplit stable and the other endoscopic equalities require $C(x)=0$.

These are internal summation criteria. They do not derive the shift from auxiliary character data, establish support below the shifts, or give the multiplier estimate (3.3).
