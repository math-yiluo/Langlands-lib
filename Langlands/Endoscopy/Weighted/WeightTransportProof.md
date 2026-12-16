# Transport of Arthur’s relative weight

`Langlands.Endoscopy.Weighted.weightTransport` proves `WeightTransportStatement`
from [ArthurWeight](ArthurWeight.md). Let $y_i$ be a finite family in a
finite-dimensional real normed space $V$, and put
$K=\operatorname{conv}\{y_i:i\in I\}$ and $d=\dim_{\mathbb R}V$.
The weight $v_\mu(y)$ is the real volume of $K$ for the chosen additive
Haar measure $\mu$ on $V$.

Let $e:V\to W$ be a real linear equivalence to another such space, and let
$\nu=c\,e_*\mu$ be the target Haar measure with $c>0$. For $r>0$ and a
common translation $t\in W$, the formula is

$$
v_\nu\big((t+r e(y_i))_i\big)=c\,r^d v_\mu(y).
$$

Linearity gives $t+r e(y_i)=t+e(r y_i)$. Thus the new vertex set is the
translate of the image under $e$ of the dilated vertex set. Applying
`convexHull_vadd`, `LinearMap.image_convexHull` and `convexHull_smul` gives

$$
\operatorname{conv}\{t+r e(y_i):i\in I\}=t+e(rK).
$$

For any $S\subseteq V$, translation invariance and the measure hypothesis give

$$
\nu(t+e(S))=\nu(e(S))=c\,\mu(e^{-1}(e(S)))=c\,\mu(S).
$$

Indeed, finite dimensionality makes $e$ a homeomorphism, hence a measurable
embedding for the Borel structures. Its `map_apply` formula therefore applies
to $e(S)$, and injectivity identifies the preimage with $S$. This accounts
for the entire change of coordinates.

Taking $S=rK$, `Measure.addHaar_smul_of_nonneg` gives
$\mu(rK)=r^d\mu(K)$ in the source space. Lean converts the product to real
volume using `ENNReal.toReal_mul` and $r^d\ge 0$. The exponent is the
ambient dimension even for a family that does not affinely span $V$.
The argument also covers the empty family and dimension zero.
