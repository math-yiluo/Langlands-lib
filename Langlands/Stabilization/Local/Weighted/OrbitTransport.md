# Transport of a centralizer measure

Mœglin–Waldspurger, volume 1, II.1.5, p. 196, associates a geometric distribution to a point together with a Haar measure on its neutral centralizer. The following definitions express the change of coordinates on this input. They use the reference row of `PointMeasures` to read the normalization common to all its rows.

Write $q=x^{-1}p\alpha(x)$, and let $dh_p$ and $dh_q$ be the chosen centralizer measures. `Ratio P p x c` requires a continuous group isomorphism of the neutral rational centralizers given by $a\mapsto x^{-1}ax$ that pushes $dh_p$ to $c\,dh_q$, with $c>0$. The quotient integral computed with $dh_q$ is consequently $c$ times the one computed with the transported measure.

Let $d_r$ denote the square root of the bottom discriminant evaluated at the chosen semisimple part for $r$. The coefficient `factor P p x c` is

$$ c\,\omega(x)^{-1} d_q/d_p. $$

The inverse character comes from left translation $y\mapsto x^{-1}y$ of the quotient variable. Keeping the two discriminants in the formula makes the normalization visible even when the Jordan data are supplied independently.
