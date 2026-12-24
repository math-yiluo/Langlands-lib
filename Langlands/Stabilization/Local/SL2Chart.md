# Orbital coordinates for the split spherical calculation

For the split diagonal torus in $SL_2(\mathbb Q_3)$ identify $T$ with
$\mathbb Q_3^\times$. Use the height of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VIII.1.1, p. 935, in units of
$\log 3$. Thus `degree u` is $-\operatorname{ord}_3(u)$. The torus chart
uses evaluations on all elements, and `Regular` restricts these indices
to $u\ne u^{-1}$. These are the split strongly regular inputs for the
identity in VIII.4.4, pp. 975–978.

The ambient test space here is the spherical **line**. Its coordinate $c$
represents $c1_K$. The normalized split orbital integral is written using
the off-diagonal variable $y$ as in `SL2Shell`. Its integrand is zero
outside the integral ball since $y$ is a matrix entry. The Haar measure
lines are in the trivializations fixed by that calculation.

`ChartStatement` uses `ShellStatement` to give height zero and unweighted
value one at $u=2$, existence of the represented Schwartz–Bruhat tests, and
injectivity of passage from the line to its orbital quotient. It also gives
linear independence of the regular point masses on the torus quotient.
Consequently `fromValues v` pairs the mass at $u$ with the test of
coordinate $c$ to give $c v(u)$. It uses the algebraic left inverse of
the linear combination map to extend from this span to the whole dual.
Only the values on regular point masses enter the split calculation. No
geometric meaning is asserted for the extension off their span.
