# The signed orbital sum for a geometric norm and an absolute factor

`SignedGeometricRowsStatement` evaluates the twisted sum in the
[signed ray setting](SignedRayRows.md). It uses a geometric matching
relation and tests the factor inputs on fixed exponentials. The
transporters to those exponentials and the local centralizer volume
coefficients are conclusions.

Take the signed twist $\theta$ on $G=\mathrm{GL}_{n+1}(E)$ and the
embeddings of the fixed group $H$ and skew Lie space $T$ as in
`SignedRayRowsStatement`. Use the same hypotheses on the local fields,
measures, exponential chart $e$, trace pairing, commutators $d_x$,
opposite shift $z$, twisted push $P$ and integral-one test $u$. Write
$\delta,\tau$ for the two moving moduli, $r=\dim\ker d_z$ and
$d_0=\dim(T/\ker d_z)$.

Identify $G$ with the rational source of `DirectProduct.Geometry` by
$\rho$ satisfying [SignedNormCoordinates](SignedNormChart.md). The indices
are the strongly regular auxiliary points. For a normalized twisted datum
$D$ assume a class system for the geometric norm relation via $\rho$.
There is a positive rescaling function on $G$ with the following properties.

* The simultaneous change of measures and coefficients $D_0$ of
  [SignedRescaling](SignedRescaling.md) preserves normalization and
  matching.
* For any `Formula` and epsilon data, set the factor of $D_0$ to the
  absolute factor `Formula.delta` via $\rho$, giving $D'$. Its measures
  are still normalized. The matching equivalence above concerns $D_0$
  alone. Agreement with the newly assigned factor needs a separate check.

Suppose the absolute factor is invariant under rational twisted conjugation
on the matching locus. Take indices $c_l$, $t_l\in F^\times$ tending to
zero, a scalar function $b$ on the indices, and $v\in T$ with separable
matrix characteristic polynomial. Put $g_l(x)=j_H(e(t_l^2 x))$. Assume
$g_l(v)$ matches $c_l$ eventually. Use a Lie row $B$ with one point $x_j$
per $H$-orbit in the matrix class of $v$ inside $T$ and self-dual
centralizer masses one. Fix a [factor ray](FactorRay.md) $Q_j$ for each
point. Eventually, whenever $g_l(x_j)$ matches, require that the pieces
at this fixed exponential have full torus source coordinates, target root
$b(c_l)$, and a presentation by $Q_j$ at $t_l$.

Eventually the row indices inject into the rational class indices at $c_l$.
There are transporters from the selected representatives to $g_l(x_j)$
at which the unique centralizer volume coefficient for $D'$ is $\tau^{-1}$.
All leading arguments are regular and the leading products $w_j$ have
norm one when the corresponding rays satisfy `Unitary`. Give $B'$ the
weights $w_j\sqrt{|\det' d_{x_j}|_F}$ on the same orbits. For each test
$\varphi$ the following holds eventually, with $O_y$ taken for $D'$
and $f_l$ the tensor lift of the regular dilation of degree $d_0$ at $t_l$.
$$
 b(c_l)\sum_y D'.\mathrm{factor}(c_l,y)O_y(f_l)
 =\epsilon(\Phi.\mathrm{action}.\mathrm{character})
   \frac{\sqrt{\tau}}{\sqrt{\delta}} |t_l|_F^{-2r} B'(\varphi).
$$
The sum runs over the entire representative list at $c_l$. This is an
internal consequence of geometric norm support, the local absolute row
comparison and the common rescaling. It leaves the construction of the
geometric coordinates, the initial match and the factor data as inputs.
