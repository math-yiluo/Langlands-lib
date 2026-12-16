# Diagonal weights of the determinant parameters

Let $B$ be an ordered block shape of $n$ and $F$ a field in `Type`.
The definition `diagonalBlockCharacter F B j` restricts the determinant
character `blockCharacter F B j` of the standard parabolic to the full
diagonal torus through the standard Levi. Its exponent at coordinate $r$
is $1$ when `B.coordinateBlock r = j` and $0$ otherwise. This is the
coordinate calculation needed to evaluate roots on the block parameters.

The argument extends the calculation in `latticePairing_restrict_blockDeterminantCharacter`
to arbitrary integral cocharacter weights $e$. The maps to the scheme block
parabolic through the two standard isomorphisms agree after composition
into $\mathrm{GL}_n$, hence agree by cancellation. The restriction to the
scheme Levi is its block determinant by
`characterRestrict_blockLeviInclusion_parabolicBlockCharacter`.
On points of the multiplicative group, that determinant of a diagonal
matrix is a product of powers. Its exponent is
$\sum_a e(B.\mathrm{index}(j,a))$, which gives
`latticePairing_diagonalBlockCharacter`. Applying `latticePairing_coord`
to the weight supported at $r$ extracts the desired coordinate. The block
index equivalence gives exactly one contributing term when $r$ lies in
block $j$, and the sum vanishes otherwise.
