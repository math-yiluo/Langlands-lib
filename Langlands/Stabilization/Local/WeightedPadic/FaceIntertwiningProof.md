# Comparison by the coefficients at each height

Project the composite radical quotient to the inner one using
`faceRadicalQuotient`. The pushforward is $c$ times the inner measure,
with $c>0$ independent of the compact translate, input and parameter.

At an inner compact point $y$, normalized evaluation at $k$ uses the
composite compact point $i_L(y)k$ and scalar
$r=(\operatorname{root}_L(y)/\operatorname{root}_L(1))^{-1}$.
Each class has a representative $i_L(v)$ for $v$ in the primed inner
radical. Decompose $vy$ according to $Q$. The Levi embedding composes,
the embedded unipotent factor lies in the composite radical and the
remaining compact factor maps into the common outer compact. Thus the
composite height at $i_L(vy)k$ equals the inner height at $vy$.
By `compositeRadical` the outer root on $v$ equals its value at one,
so `StageNormalization.root_mul` gives the same normalization $r$ at
$vy$ as at $y$. Apply an algebraic linear form to the inner evaluation
and its $r$ multiple to the composite section. The scalar functions
agree under projection, and change of variables identifies the integrals
on each height fiber up to $c$.

Use the coefficient identity for each continuing fraction. After scaling
the inner output by $c$, the tested numerator coefficients on both sides
are convolutions of the respective denominators with the same function
of height. Multiplying each numerator by the other denominator gives
equal coefficients by switching two finite sums. The proof evaluates
these products on a finite set containing both sums of supports. It then
divides by the nonzero denominator values. This argument needs no common
open set of convergence. Separation by the algebraic dual, uniqueness
of sections from compact values and injectivity of the inner target
inclusion give the equality of vectors.
