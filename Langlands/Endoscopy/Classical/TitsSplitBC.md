# Tits lifts for the split symplectic and odd orthogonal groups

In `Langlands.Endoscopy.ClassicalTits.BC`, `frame F b n` reads the matrix
of the actual group `SplitBC.points` of rank $n$ over a p-adic field $F$.
It uses the alternating or symmetric antidiagonal basis of AGIKMS A.3,
pp. 140–142. In the odd orthogonal case the group already includes the
determinant-one condition. Both groups are connected in the algebraic sense.
The full ambient group is used for `Frame.connected`.

For common flag cuts $c$, `level b c` uses the negatives of the first $n$
entries of `SplitBC.cutLabel b c`, the identity Galois action and no extra
component. Negating the labels puts the level in the dominant chamber.
The labels record the successive GL blocks and the remaining classical space
of the standard parabolic of `SplitBCJacquetCell`.

`BC.GeometryStatement` asserts the following for every such flag.

* The frame realizes the level with `SplitBC.standardParabolic F c` in the
  sense of `TitsProduct`. In particular every split central cocharacter has
  the specified diagonal matrices and gives central values on the Levi.
* Conversely, `Frame.Exhausts` says that any integral exponent vector
  admitting a realization as in `Frame.Represents` belongs to the split
  central lattice.
* For every target flag the frame satisfies `Frame.Transport`. Thus every
  based relative map has its specified representative in the rational group,
  and conjugation carries the actual source Levi onto the actual target Levi.
  Neither type has the parity condition of special even orthogonal groups.

These assertions specialize the based representative and central torus in
AGIKMS §1.7, pp. 23–24, to the two matrix groups. `BC.correction` applies
`product` of `TitsProduct` to a path of three flags and two relative maps,
given `ProductStatement` and `BC.GeometryStatement`. Its field `p` gives a
`GenericIntertwining.LiftProduct` on the standard parabolics, with the
inverse discrepancy and square recorded in `Correction`.

For use in describing the precise Weyl range, `Frame.Classifies` defines a
separate condition on two flags. An element transports the connected Levis
exactly when it can be written in the given coordinates as $N(a)m$ for a
unique allowed based relative map $a$, with $m$ in the connected source Levi.
The uniqueness concerns $a$. This condition is separate from `BC.GeometryStatement`.
