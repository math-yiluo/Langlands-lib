# Product coordinates for the outside fixed space

`heckePureTensors` proves `HeckePureTensorsStatement` assuming
`HeckeOutsideHaarStatement`. For a trivial central subgroup, the
multilinear realization `PureTensors` and the volume comparison
`Calibrated` give a `ProductBasis` with Haar scalar $c$ satisfying
$bc=1$, where $b$ is the test scaling.

Choose a Hilbert basis in every local space. The pure tensors of
the basis vectors form an orthonormal family
by the product formula for the inner product. Unequal tuples have a
coordinate where the inner product vanishes. Extend this family to a
Hilbert basis, reindexing it by the sum of the original tuple type and
the complement of its image.

Fix an extra basis vector. The continuous linear functional obtained
by pairing against it vanishes on all tuples of basis vectors. Induct
on the set of coordinates allowed to take arbitrary values. For a new
coordinate, hold the other values fixed and compose the functional
with the corresponding partial linear map of the tensor. Its kernel
is closed and contains the local basis by induction, hence contains the
whole space. This proves vanishing on all pure tensors. The closed kernel
of the original functional then contains all outside fixed vectors by
the totality assumption.

Write $p$ for projection in the chosen coordinates and $i$ for insertion.
If $u(x)\ne 0$, then $u(x)=1$ and $i(p(x))^{-1}x$ belongs to the outside
units. Indeed, it projects to the identity and has the same finite
coordinates as $x$ off the displayed set. Thus on a pure tensor the
action of $x$ agrees with that of $i(p(x))$. For local basis vectors
$e_{v,j_v}$ and their tensor $e_j$, equivariance and the product
pairing therefore give

$$
u(x)\langle e_j,R(x)e_k\rangle
=\prod_{v\in S}\langle e_{v,j_v},P_v(p(x)_v)e_{v,k_v}\rangle .
$$

The local Haar measures are sigma-finite by second countability and
local compactness. Their finite product $N$ is Haar. Apply
the assumed outside projection result to this product to obtain the
positive scalar $c$. Evaluating the projected measure on the set $E$
from `Calibrated` gives $b c N(E)=N(E)$. The finite positive volume
allows cancellation, proving $bc=1$.
