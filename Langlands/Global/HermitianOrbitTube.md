# Orbit rectangles from shrinking stabilizer balls

`IsOrbitTube` describes the map $(z,t)\mapsto k(z)w(t)$ for a continuous
family $k$ fixing the projection $p$ under left multiplication and a continuous
section $w$ parametrizing part of the orbit. The composite $p\circ w$ is
continuous and injective, and pushes the parameter measure forward to the orbit
measure. The projection is also invariant under the stabilizer homomorphism $j$.

`IsOrbitTube.rectangle` applies `isOrbitRectangle_product` to the image of
a ball times an open or compact parameter set. The two required images are
measurable because continuous images of these locally closed sets are
sigma compact under the countability and local compactness hypotheses.
Injectivity recovers the measure of the parameter set.

`HasUniformOrbitScale.tubeVolume` combines this rectangle with a fixed
rectangle $(C,D,O)$ for a second group. Suppose the product stabilizer mass
on the resulting rectangle is $u$ times a ball image mass with leading
coefficient $a$ in degree $n$. Write $s$ for the uniform rectangle scale
and $\xi'$ for the second orbit measure. Then the tube volume for the first
ambient measure scaled by the second ambient mass of $C$ has coefficient
$a (u\,\xi'(O) s^{-1})_{\mathbb R}$, relative to the parameter measure.
This follows by solving the product rectangle mass identity for the scaled
ambient measure, checking eventual finiteness and passing to the real limit.
