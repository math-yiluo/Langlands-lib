# Finite height differences across unit walls

For a finite set $J$ of ordered pairs $p=(i,j)$ and real steps $t_p$,
`wallMultiplier` is the function

$$
  m(z)=\prod_{p\in J}\big(\exp(-t_p(z_i-z_j))-\exp(-t_p)\big).
$$

Each factor is the difference of the height character of the shift
$t_p(e_i-e_j)$ and its value on the wall $z_i-z_j=1$. These are the
factors in the first argument of the Weyl test before conjugation. If $s$
lies on none of the selected walls, `exists_wallMultiplier_ne_zero` chooses
steps so $m(s)\ne0$ by separation of characters in one variable.

`wallMultiplier_factor` factors $m$ as the product of the linear wall
factors and an entire quotient bounded on every strip of bounded real
parts. In one variable the quotient is the divided difference of
$z\mapsto\exp(-tz)$ at $1$. The complex removable singularity theorem for
`dslope` gives holomorphy. On the closed unit disc about $1$ compactness
gives a bound, and outside that disc one can bound the numerator directly.
Multiply the individual estimates with the real bound doubled to cover
differences of coordinates.

`HasDominantBounds.multiplier_segment` implements a variation of
`HasDominantBounds.regular_segment`. At the right endpoint all ordered
equal-label pairs have gap at least $1+\delta$ for some $\delta>0$. At
the left endpoint the same bound is required only outside $J$, a subset
of those pairs. Both real profiles are weakly decreasing. Throughout the
segment, each unselected denominator has norm at least $\delta$ by
convexity. `HasDominantBounds.cancel` gives holomorphic, polynomially
bounded coefficients with just the factors in $J$ cleared. Multiplying
by the bounded quotient produces regular coefficients along the full
segment that agree with $m g$ on the right plane. No value of the
original coefficient at a pole is required.
