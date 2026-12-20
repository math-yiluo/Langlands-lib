# Local Haar volume by integrating in two orders

`Langlands.Endoscopy.Generic.chartVolume` proves `ChartVolumeStatement`.
It constructs a compact open ball $B$ around zero and normalizes the
additive Haar measure $\mu$ and left Haar measure $\nu$ by
$\mu(B)=\nu(e(B))=1$. The goal is $\nu(e(K))=\mu(K)$ for every compact
$K\subseteq B$.

## Right translation in coordinates

The strict derivative of the error
\[
 E(x,y)=e^{-1}(e(x)e(y))-(x+y)
\]
is zero at $(0,0)$. Thus $E$ has Lipschitz constant at most $1/2$ on a
neighborhood of $(0,0)$. Choose a closed ball $B$ of positive radius at
zero so small that $B\times B$ lies in this neighborhood, $B$ is in the
chart source and $e(x)e(y)$ lies in the chart target for $x,y\in B$.
The max metric on the product allows the same radius in both variables.
Properness gives compactness and the ultrametric makes $B$ open.

For $y\in B$ put $P_y(x)=e^{-1}(e(x)e(y))$. Then $P_y(0)=y$ and
$P_y(x)-x=y+E(x,y)$ has Lipschitz constant at most $1/2$ in $x$.
Extend this perturbation by zero off the clopen ball. The extension is
continuous, so `map_closedBall_add_perturbation` applies. The output ball
centered at $y$ equals $B$ by the ultrametric inequality. Consequently
\[
 \mu(P_y^{-1}(K)\cap B)=\mu(K)
\]
for each compact $K\subseteq B$. The same inequality applied to the
identity plus the perturbation gives $P_y(B)\subseteq B$ pointwise.

## Comparing sections of a product set

The set $H=e(B)$ is compact and open, contains the identity and is
closed under products since $e(P_y(x))=e(x)e(y)$ on the ball. For each
$h\in H$, the nonempty compact subsemigroup $hH$ contains an idempotent.
In a group this element is the identity, so $h^{-1}\in H$.

For compact $K\subseteq B$, the set $e(K)$ is compact by continuity on
the chart source. With the chosen normalizations, measure
\[
 \{(x,h)\in B\times H : e(x)h\in e(K)\}
\]
using the product of the restricted measures. Extending $e$ by the
identity element off $B$ gives a continuous map for the measurability
argument. At fixed $x\in B$, the section $e(x)^{-1}e(K)$ lies entirely
in $H$ and has measure $\nu(e(K))$ by left invariance. At fixed
$h=e(y)\in H$, the section is $P_y^{-1}(K)\cap B$ and has measure
$\mu(K)$. Integrating in the two orders gives the claimed equality,
which supplies `LocalHaarChart e`.
