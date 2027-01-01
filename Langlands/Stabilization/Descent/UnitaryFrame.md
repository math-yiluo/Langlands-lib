# Diagonal coinvariants at the unitary identity

Use the quasi-split chart of `UnitaryChart`. The coordinates implement the
torus and Weyl actions of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.1.1, pp. 749–750, in this example. Matrix
indices in Lean start at zero. In the formulas below they start at one.

`Diagonal` specifies an actual `MW.Frame`, with diagonal torus and upper
triangular Borel in the chart. Its isomorphism `ab` takes the conorm of
$\operatorname{diag}(x_1,x_2,x_3,x_4)$ to
$(a,b)=(x_1x_2,x_1x_3)$. Indeed, the pinned involution reverses the four
entries and inverts them. Both products are unchanged by this operation
because the determinant is one. The kernel of the product map consists
of $(v,v^{-1},v^{-1},v)$ and is the image of $1-\theta$ on the diagonal
torus. A section of the product map on points is $(1,a,b,(ab)^{-1})$.

`UnitaryFrameStatement` requires existence of such a frame for each chart
and the action formulas for every such frame. The transported identity
has image `mu` with coordinates $(-1,1)$. On coinvariants the Galois
action in the pinned group is entrywise. The shift of the twisted origin
is separate. A scalar $z_\sigma$ gives $(z_\sigma^2,z_\sigma^2)$, so
both signs change precisely on the outer coset.

## Stabilizers

`UnitaryWeylStatement` describes the action on the whole quotient torus.
The permutations commuting with reversal act by independent inversions
and interchange of the two products. In particular $(23)$ interchanges
them. The independent inversions form the stabilizer of $(-1,1)$ and are
exactly the image of the normalizer in the connected centralizer of the
transported point. These two Weyl groups have orders eight and four,
respectively. The condition `chamber` uses `MW.Frame.Based` at the
identity Galois element, hence tests the Borel of the connected
centralizer. Only the identity of the order-four group preserves it.
This calculation precedes imposing any further condition of commuting
with a Galois action. It concerns the stabilizer at one point, while a
Galois correction can transport the positive system from another point.
