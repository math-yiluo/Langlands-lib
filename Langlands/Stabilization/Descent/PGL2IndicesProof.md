# Two components and one rational class at the projective involution

`Langlands.Stabilization.Descent.pgl2Indices` proves
[`PGL2IndicesStatement`](PGL2Indices.md) under `PGL2InvolutionStatement`,
`PGL2QuotientStatement` and `PGL2CentralizerStatement`. It computes `Counts`
for every point satisfying `AtPoint` in an input over $\mathbb Q$. Write $Z$
for the full centralizer, $T=Z^\circ$ and $K=\overline{\mathbb Q}$.

## Passing to projective coordinates

By `AtPoint` the twist is the identity and the rational section is `point q`
for the given adjoint quotient $q$. The equivalences in `Coordinates` are
specified on images of lifts from $\mathrm{GL}_2$. These images exhaust the
field points, since each projective class has a matrix representative and
both coordinate maps are bijective. Consequently `coord_map` can check
compatibility with any coefficient map on a lift, using naturality of $q$
and of `GeneralLinear.affinePointsEquiv`. This gives compatibility both with
extension to $K$ and with every Galois automorphism of $K$.

The rational section has coordinate $[M]$, where
$M=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, and extension
preserves this matrix. The stabilizer condition $x^{-1}[M]x=[M]$ identifies
the full centralizer with `full` in either field. By `Preimage` and
`mk_mem_torus`, membership in the image of $T$ is equivalent to membership
in `torus` in the same coordinates. The given isomorphism of the stable
centralizer with $T$ commutes with their inclusions, so the two subgroup
functors have equal images in the ambient group.

## Computing the indices

The [field calculation](PGL2InvolutionProof.md) gives the relative index
of `torus` in `full` as two over each field, with the second coset represented
by the rational reflection $[\operatorname{diag}(1,-1)]$. `rational_order`
transports that index over $\mathbb Q$ using `rationalCoeffEquiv` and
inversion between the two coset conventions. `schemeCentralizer` identifies
the resulting quotient with the rational component quotient of $Z$.
Equality of the stable and neutral images gives `Centralizer.iota` the same
order. Over $K$, `geometric_order` composes the inclusion of $Z(K)$ with
projective coordinates. Its range is `full K`, and injectivity of the
inclusion identifies the preimage of `torus K` with the image of $T(K)$ in
$Z(K)$. Thus `Subgroup.index_comap` gives geometric order two.

For `Centralizer.tildeIota`, `stable_bound` sends each fixed stable coset to
the component of the inverse of its chosen representative in $Z(K)$. If two
such components coincide, the ratio of the representatives belongs to the
neutral subgroup, hence to the stable subgroup. This proves injectivity and
gives the upper bound two. The product formula in `stableIndexCount` gives
the lower bound since `iota` is two and `j` is positive.

For `Input.FixedXi`, inclusion in the geometric quotient gives the same
upper bound. The identity coset is fixed because the inclusion of $T$ is
Galois equivariant. The fixed order is therefore positive. By
`descentRationalXi` it equals
$$
2\,\bigl|\ker[H^1(\mathbb Q,T)\longrightarrow H^1(\mathbb Q,Z)]\bigr|.
$$
It follows that the fixed order is two and the pointed kernel has order
one. The fixed-coset criterion in `descentNeutral` identifies
`DescentNeutral.Test` with fixed order one, so the test fails here.

## The parameter fibre

A stable transporter $x$ has $x\sigma(x)^{-1}$ in the stable subgroup for
every $\sigma$. The image equality and the coordinate comparisons above
turn this into the torus condition in `PGL2Involution.Stable`. The field
statement at $t=0$ in the chart $tI+M$ then gives rational conjugacy.
`rational_conjugator` pulls back the inverse of the field conjugator to
match the convention $g^{-1}ag$. Conversely, a rational conjugator extends
to a geometric transporter with trivial Galois differences. Thus the stable
orbit of the given point equals its global rational orbit.

Finally, if the class of $b$ has the prescribed label, injectivity of
`P.chi` and `P.stableClass_eq` identify its stable orbit with that of $a$.
Reflexivity puts $b$ in this orbit, hence in the rational orbit of $a$.
The twisted conjugation law gives equality of the two rational orbits.
Conversely `P.stableClass_eq` gives the required label for the class of $a$.
This proves that the summation fibre in `Input.Parameters.invariant` is a
singleton, independently of the value of any distribution.
