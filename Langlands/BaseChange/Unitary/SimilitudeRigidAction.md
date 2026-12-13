# Rigidity on the infinitesimal kernel

`SimilitudeRigidAction` excludes generalized fixed vectors of length two in
the kernel of a homomorphism. It descends along injective equivariant maps
preserving the kernel.

For an element $g$ of a split torus, use the faithful diagonal representation
as in `SimilitudeSplitRigidity`. Suppose $x$ reduces to the identity and
$b=x^{-1}gxg^{-1}$ commutes with $g$. Both $x-1$ and $b-1$ have entries in the
square-zero ideal, so $xb-x=b-1$. Thus $gx-xg=(b-1)g$ commutes with $g$.
An entry of $gx-xg$ vanishes for equal diagonal weights by construction and
for unequal weights because the difference of the weights is a unit. Hence
$x$ commutes with $g$. This argument works over dual numbers of any coefficient
algebra over the splitting field.
