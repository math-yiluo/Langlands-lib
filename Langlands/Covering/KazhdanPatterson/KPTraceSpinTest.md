# The polar spin coefficient of a spherical test function

For a `RealSpinCover` let $c(g)$ be the normalized spin trace of its lifted
polar factor on the subgroup of positive determinant, extended by zero on
the other component. For a compactly supported continuous function $F$ on
the real general linear group with projection $p$ from the cover, `test`
forms the function

$$g\longmapsto c(g)F(p(g)).$$

In a Hausdorff topological cover this function is continuous since the
positive subgroup is open and closed and the spin factor is continuous on
it. The kernel is precisely the image of the spin scalar signs. This makes
the projection proper, so the pullback has compact support. A scalar sign
acts on the function by that sign, by linearity of the Clifford scalar
coordinate.

The coefficient is cyclic under spin elements by polar equivariance and
cyclicity of the spin trace. For a lift $d$ of a coordinate reflection,
$dg$ and $gd$ have the same determinant downstairs. When this determinant
is positive their lifted polar factors are conjugate by $d$. The Clifford
reflection formula preserves the empty subset coordinate and hence their
spin traces coincide.

If $F$ is bi-invariant under the orthogonal group, these cyclic symmetries
pass to the test function. Its left spin translates at $g$ have the form
$s\mapsto \operatorname{realSpinTrace}(s\operatorname{spin}(g))F(p(g))$
on positive determinant, and vanish on negative determinant. The spin
basis expansion therefore gives `IsSpinRadial`, the property required by
the real Abel power recursion.
