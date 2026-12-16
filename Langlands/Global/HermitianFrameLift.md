# Small neighborhoods of real Hermitian frames

Consider the real level chart of `HermitianRealCoarea`. Write $\tau$ for the
extended involution and $L$ for the symmetric lift of the trace coordinates.
At a point $(x,y,z)$ with $y$ invertible, `frameLevelShift` adds
$\tau(y)^{-1} L(v)/2$ to the last entry. In chart coordinates this translates
the level by $v$ and leaves the other coordinates fixed. This follows from
the formula for `hyperbolicLast`. For fixed $v$ the shift is injective
even with the totalized ring inverse, since the increment only depends on $y$.

Suppose $g$ parametrizes frames of a fixed rational level near the origin
in a finite dimensional real normed space $E$, and the middle entry of
$g(0)$ is one. Varying the level of $g(e)$ by $v$ gives `frameFiberLift`.
If $g$ has strict derivative $d$ at zero then the lift has strict derivative

$$ D(v,e)=d(e)+(0,0,L(v)/2). $$

The derivative of the inverse contributes zero because $L(0)=0$.
When $D$ is invertible and the full level chart preserves the specified
product measures, `frameMeasure_ball_volume` gives the leading coefficient
of the fiber measure of $g(B(0,r))$ at order $r^{\dim E}$. It is

$$ \frac{(dx\otimes dx\otimes dx)(D(B(0,1)))}{dv(B(0,1))}, $$

where the numerator uses a ball in the product of level coordinates and
$E$, and the denominator a ball in level coordinates. The theorem also
identifies the image neighborhood filter with the relative neighborhood
filter in the level and gives measurability for sufficiently small positive
radii. These conclusions specialize `IsFiberChartLift.volume`, `.map_nhds`
and `.balls` from `FiberBallVolume`. To pass from the trace tuple to the
frame value, the parametrization lands on the specified frame level locally
and the entire level has the specified trace tuple.
