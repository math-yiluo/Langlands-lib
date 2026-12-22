# Signed permutations of hyperbolic pairs

Let the orthogonal degree of the product shape be $2(m+1)$.
`pairCoordinates` writes the complex standard space of the even orthogonal
group in hyperbolic pairs, using `torusPairs` and the increasing chamber
order of `ProductRealTorusShift`. For a signed permutation $u$, `pairMove`
exchanges the two axes in each marked source plane and moves each plane
$i$ to $u_1(i)$. This is an isometry because in these coordinates the
pairing is the sum of $v_1w_2+v_2w_1$ over the planes. The construction
acts in the full complex orthogonal group and makes no assertion about
representatives in the real Weyl group.

`det_pairMove` proves that the determinant is `flips u`, the product of
one minus sign for each exchange. Indeed, separating the first and second
coordinates conjugates a permutation of the planes to two copies of the
same permutation operator. Its determinant is the square of the
permutation sign. For the exchanges the determinant of the block diagonal
map is the product of the two-dimensional determinants, computed in the
standard pair basis.

`pairCoordinates_action` computes the standard action of the elliptic
composition attached to a normalized weight cocycle. On the plane at $i$,
first swap the coordinates if the Weil element has odd parity. Then
multiply the first coordinate by $(z/\bar z)^{e_i}$ and the second by
its inverse, where $z$ is the complex part of the Weil element. The
formula follows by cancelling the subtraction in `torusBase_axis` with
the half-sum contributed by `IsEllipticLift`. Exchanging the axes inverts
the scale factor and commutes with the parity swap.
`pairMove_intertwines` therefore intertwines the standard actions for the
ordered exponent and `Chamber.exponent` of the given signed permutation.
This derives the determinant and intertwining formulas from the explicit
pair realization of the elliptic lift.
