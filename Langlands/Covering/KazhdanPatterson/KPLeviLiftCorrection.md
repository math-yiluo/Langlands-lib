# Correcting a block lift by a coefficient character

When comparing two splittings inside a KP block, their ratio may be known to vanish only on a subgroup of determinant classes. This module gives an algebraic extension argument for this situation. It applies to an arbitrary abelian coordinate in place of the determinant.

Let $d:G\to D$ be that coordinate and $J\le D$ contain every $n$th power. Let $f$ lift a map from $G$ into the base of a central extension by $\mu_n(K)$. Given $j:L\to G$, suppose another lift $g$ over $L$ has the same projection as $fj$, and agrees with it when $dj$ lies in $J$. With a primitive $n$th root in $K$ and a faithful complex coefficient character, `exists_correctedLift` produces a character $\delta:D\to\mu_n(K)$ killing $J$ such that `correctedLift` sends $j(x)$ to $g(x)$. It multiplies $f$ by the central image of $\delta d$, preserving the projection and all values over $J$.

The proof takes the ratio of the two lifts in the central extension. `exists_coefficient_extension` applies the character extension argument from `KPMeticFactor` to its complex realization through the map to $D/J$. Every value of the resulting character has $n$th power one. Surjectivity onto these roots from `KPTraceLevelCorrection` and faithfulness give a multiplicative lift back to the coefficient group. The result is algebraic and imposes no topology on $D$.
