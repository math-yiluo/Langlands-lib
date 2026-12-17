# A diagram-fixed representative of a real coadjoint orbit

[Kaletha–Mezo, §6.9, pp. 71–72 around (6.9.3)](https://arxiv.org/abs/2605.06922v1) use a representative of the generic Harish-Chandra parameter which is stable under the pinned automorphisms. The reflection in the even orthogonal model is `EvenOrthogonal.epsilon`. The following construction starts with the coadjoint limit condition `InCone` in the signed chart model. It concerns the real orbit of a functional, leaving the link to generic representations separate.

## Recovering a chart

`RealEllipticAlignmentStatement` asserts an inverse construction to the frame of `EllipticFrame`. Let $C_r$ be the change to split coordinates for a square root $r$ of $d$ with $\bar r=-r$ for even $m$ and $\bar r=r$ for odd $m$. Suppose a paired isometry $Q$ satisfies the signed column rule for $s$ and commutes with exchange of the last two axes. The assertion asks for a real signed chart and its complex chart $E$ with frame $Q$ and $E.\mathrm{mirror}=\epsilon$ over $\mathbb C$.

The derivation motivating the assertion is to take the coordinates of $Q^{-1} C_r$ in isotropic pairs. The column rule turns conjugation into signed exchange on each pair. Its fixed subspace consists of pairs $(z_i,s_i\bar z_i)$, whose first coordinates give the real chart. The exchange on the last input pair becomes the same exchange in the split output coordinates, hence the sign change of the last binary coordinate before applying $C_r$. This explains the additional reflection equality. The assertion allows either orientation and includes $m=0$.

## Normalizing a diagonalizer

The remaining results take $m>0$. Suppose $h$ carries the diagonal Lie element with strictly decreasing positive ordinary frequencies and final frequency zero to a diagram-fixed element, and $Q=\rho(h)$ has the signed column rule. `normalize` uses the regular centralizer calculation and `fixed_diagonalizer` to obtain a diagram-fixed diagonalizer $f=h\iota(v)$. A second right multiplication by a diagram-fixed point of the spin torus cancels the multipliers of $v$ on the ordinary planes. This gives $g=h\iota(z)$ fixed by the diagram action $A$, with $z$ projecting to $1$ on all ordinary axes.

To check the remaining pair, write $\theta$ for the diagram action on the torus. The ratio $h^{-1}A(h)$ is $\iota(z/\theta z)$. Simultaneous exchange of the last rows and columns preserves the signed column rule. If both $Q$ and its product with a diagonal torus matrix satisfy the rule, every multiplier has modulus one, by cancellation at a nonzero entry in each right column. The last multiplier of $z/\theta z$ is the square of that of $z$. Thus the latter also has modulus one, and the corrected diagonalizer still has the original signed columns.

## Real translation and splitting

`from_cone` assumes the orientation and chart-recovery assertions, the corner, Killing, singular, triple, cone and exponential assertions, and `EllipticVector.Lemmas`. It uses compatible vector, torus, Lie and pinning data with the real and diagram actions, a complex covering, and an opposite Bruhat cover with middle subgroup normalizing the torus. For the square root above and strictly decreasing positive ordinary weights, the limit condition on the given chart differential gives both alternating signs and `Aligned`.

First the determinant-one orientation yields a lift and the column rule gives reality. The local exponential argument and dilation place a real translate on the principal section. `of_meets` gives the signs. For the second conclusion, `of_meeting` uses the singular section theorem to fix the section element under the diagram action. If $h\cdot Y=q\cdot Z$ with $q$ real and $Z$ in the section, it normalizes $q^{-1}h$ and applies the chart-recovery assertion. The new differential takes $T$ to the original differential at $q\cdot T$ by invariance of the Killing form. The vector splitting result applies with real translating element $1$ at $Z$. Its conclusion `Trivial` allows a further diagram-fixed representative inducing the same torus embedding and the same Lie element. No diagram invariance of the original differential is required.
