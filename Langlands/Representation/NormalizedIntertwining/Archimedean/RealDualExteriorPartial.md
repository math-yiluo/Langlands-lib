# Projection for the two partial inductions

`ExteriorStepEntry k d J X` groups the input for one block of rank
$2(k+1)$. It records that $J$ is irreducible admissible, that the
shifted exterior tensors on $X$ satisfy the upper bound in every degree,
and that in degree $k+1$ the centered character for $d$ projects the
tensor onto a copy of $J$. All trace shifts are $1/2$.

`realDualExteriorPartial` takes two such entries of lengths $1$ and $k+1$
for a parameter $d$ of positive weight. The singleton has outer shift
$(k+1)/2$ and the other entry has shift $-1/2$. The two positions can be
in either order. Assume the induction of the two original blocks is
nonzero and has the full centered character for length $k+2$. The same
character projects the induction of the two input blocks $X$, tensored
with the shifted dual exterior power of degree $k+2$, onto a copy of the
original induction.

This is a specialization of `realDualExteriorProjection`. Write $e,w$ for
the exponent and weight, $u=e+w/2+1$ and $v=e-w/2$. Then
$\Re(v)\leq\Re(u)-2$. The shifted upper endpoints $u+(k+1)/2$ and
$u+k/2-1/2$ differ by one. `centeredPairParameter_strings` gives the two
strings for each entry and the full induction. Thus
`realDualExteriorIsolation` gives the required isolation for both orders.
The degree on the first block in each order equals its rank times the
trace shift, as required for the projection theorem.
