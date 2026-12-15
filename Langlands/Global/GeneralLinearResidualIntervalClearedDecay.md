# Decay after cancellation of moving factors

In the interval contour method of Mœglin and Waldspurger (1989, §III.5–III.6), a sum of meromorphic terms can be holomorphic across a hyperplane where individual terms have poles. This module derives a sufficient estimate for applying `IsRegularIntervalStrip` to such a sum. The analytic continuation and the bound on the product are hypotheses.

`norm_le_of_cleared_disc` considers a complex function $f$ differentiable on the closed disc of radius $nR$ about $x$, where $n$ counts the indices in a finite set $S$ and $R>0$. If
$$
\left|\prod_{i\in S}(z-q_i) f(z)\right|\le M
$$
on this disc, then $|f(x)|\le (2/R)^n M$. The roots may coincide. For the induction step, reserve one factor $z-q_i$. By induction on discs of radius $(n-1)R$ centred within $R$ of $x$, one bounds $(z-q_i)f(z)$ there. If $|x-q_i|\ge R/2$, division gives the claim at $x$. Otherwise the same lower bound holds on the circle of radius $R$. Apply the maximum modulus principle to $f$ on the enclosed ball.

`HasClearedIntervalStripDecay` requires such auxiliary discs centred at zero through each value of the strip function. The slices and roots can depend on the point. The index set, radius per factor, constant and exponent are uniform. The product bound includes the inverse power of one plus the norm of the full imaginary coordinate from `HasIntervalCentreStripDecay`, with exponent greater than its real dimension. Applying the disc estimate gives `decay` with the same exponent. With almost everywhere differentiability on the original strips and joint measurability, `regular` supplies the hypotheses for a pole-free shift.
