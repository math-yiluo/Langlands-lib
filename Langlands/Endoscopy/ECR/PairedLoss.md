# Paired support losses on induced products

This calculation is motivated by ordinary support in Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin. Fix a segment $\Delta$. Let $L$ be the adjusted Aubert conjugate of the single support loss at its last member, $R$ the single support loss at its base and $P=R L$ (`pairedLoss`). These operators act on the graded integral Grothendieck group for normalized induction.

The identities `dualDeletion_special` and `supportDeletion_special` intertwine $P$ with `polynomialStep` in special quotient coordinates. `pairedLoss_mul` applies the two product rules to obtain

$$
 P(xy)=xP(y)+yP(x)+L(x)R(y)+R(x)L(y).
$$

Suppose $\Delta$ has length at least two and the residual multisegment $a$ has no last member equal to the last member of $\Delta$ and no base equal to its base. Let $x$ be the class of a product of special quotients for $a+k\{\Delta\}$, and $y$ the corresponding class after removing both ends of each copy of $\Delta$, omitting empty interiors. For the finite length induced products in `pairedLoss_induced`,

$$
 P^k x=(k!)^2 y,\qquad P^j x=0\quad(j>k).
$$

The proof applies `Ends.expansion` to the two sets of $k$ labelled ends, with a constant family of graded groups and auxiliary rank shift zero. In this family the recursive rankwise powers are ordinary endomorphism powers. `PairRule.top` counts independent orders of deletion on each side and `PairRule.above` gives vanishing after exhaustion. `evaluation_induced` identifies both evaluations with the indicated induced classes.

This result calculates the composite of the two support losses. Application to the symmetric Jacquet projection requires identifying that projection with the composite.
