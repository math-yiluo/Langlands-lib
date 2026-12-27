# Bounding the jump scalar off the wall

In the comparison of derivatives for the real cuspidal argument of
Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123, the
simple-wall estimate `Cayley.Wall.Factor.word` needs a finite-power bound
on the common jump scalar. The following sufficient condition uses one
reference test, allowing its transformed extension to vanish at the wall.

## Estimates on segments

`Cayley.Segments c f` concerns complex-valued functions $f_j(t,r)$ for
$j\ge 0$ on $0\le r\le t$ with $t$ small and positive. For each fixed $j$
the derivative in $r$ is $f_{j+1}$, the values of $f_j$ are uniformly
bounded, and $|c(t) f_j(t,0)|$ is bounded. The thresholds and bounds can
depend on $j$. `Segments.estimate` proves by induction on $m$ that
$$
 |c(t) f_j(t,r)|\le C+M t^m |c(t)|
$$
for all $r$ in the segment and sufficiently small $t$. Order zero uses
the uniform bound. The successor step applies the mean value inequality
to $c(t) f_j(t,\cdot)$ with the previous bound for $j+1$, then adds the
initial bound and uses $t\le 1$.

Suppose that for each sufficiently small positive $t$ there is an $r$ on
the segment with $|f_0(t,r)|\ge\delta t^n$, for some fixed $\delta>0$ and
natural $n$. `Segments.pole` takes $m=n+1$ and $j=0$, and restricts to
$Mt<\delta/2$. The inequality above then gives
$t^n |c(t)|\le 2C/\delta$.

## Application to the transformed Cartan

For `L : Cayley.Wall` write $V'$ for its split direction. `L.along t r`
is the point $z(t)\exp^{\sim}(rV')$. For `F : L.Test`, `L.splitWord F j`
evaluates the $j$th repeated $V'$ derivative of `F.extend` there.
`regular_along` shows that imaginary regularity of the starting point
persists along the entire split line. Imaginary roots vanish on $V'$
because they take purely imaginary values and roots are real on the
split part. `split_deriv` uses smoothness and exponential coordinates to
identify the next word as the derivative in $r$.

`split_eq` shows that the transform of $j$ copies of the normal direction
$T$ is $i^j$ times the split word at $r=0$. Indeed the projection kills
$T$, and the normalized imaginary root coordinate is one there. Thus
`Factor.bound` supplies the initial bounds, while `Cayley.bounded_word`
supplies the uniform bounds on the segments. This proves
`Factor.segments`. Consequently `Factor.pole` gives the finite-power bound
for any jump factor from the displayed lower bound on the transformed
extension of one test at one point of each segment. Existence of a test
with this property remains a hypothesis.
