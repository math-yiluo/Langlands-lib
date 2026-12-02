# The rectangle formula for a simple pole

`rectangleBoundaryIntegral` is the sum of the four oriented line integrals
from the lower left corner, counterclockwise around a complex rectangle. The
bottom and right sides have positive orientation. The top and left sides
have negative orientation.

For the integrand `1 / (s - p)` with `p` strictly inside, integrate the
logarithmic derivative on the bottom, top and right. On the left use
`log (p - s)`, since `p - s` lies strictly in the right half-plane. The
horizontal lines avoid the branch cut because their heights differ from the
height of `p`. The corner values cancel except for the differences between
the two branches at the left corners. The imaginary parts have opposite
signs at those corners, giving a total of `2πi`.

For a numerator `g` complex differentiable on the closed rectangle, the
divided slope `dslope g p` extends `(g s - g p) / (s - p)` across `p`. Its
boundary integral is zero by Cauchy–Goursat. On each edge the quotient
`g s / (s - p)` is the sum of the divided slope and `g p / (s - p)`.
Thus `rectangleBoundaryIntegral_div_sub` gives the result `2πi * g p`.
Rearranging the boundary expression compares the two upward vertical
integrals with the horizontal edge integrals and this residue.

This is the single-pole rectangle calculation used when moving one
integration coordinate in Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, Ann. Sci. École Norm. Sup. 22 (1989), 605–674, §III.6,
p. 660 (PDF p. 57), formula (3).
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
