# Complex normalized products from a single inner principal realization

`complexSigns d` is the multiplicative character of the cocharacter lattice
obtained by pairing with the tuple of values of the characters $d_i$ at
$-1$. For a Levi $C$ fitting the split twist, `complexSigns_block` computes
its value on each signed block as the determinant of the corresponding
block of the diagonal parameter at $-1$. Indeed, the determinant of a class
block is the pairing with the sum of its coordinate weights after triangularization.
Here the parameter is already diagonal and the sum is the signed block.

Take coarse and fine pinned paths with sources $C$ and $L$ respectively,
with $L$ having full split center. Assume `ComplexPrincipal` for the fine
path, the tuple $d$, the comparison lift, an outer root basis $B$, and the
coarse inducing representation $\sigma$. This includes the principal graph,
unitary irreducible inner coefficient, circle action, identity representative,
type D antidiagonal condition, compatible bases and complex root charts.
The fine blocks are the coordinate axes. `complex_signs` uses the circle
action at $-1$ on these axes and `LatticeAction.descend` to transfer the
lattice action through the principal graph. Thus `complex_block_action`
gives the required determinant signs when the split twist fits $C$.

For `complex_principal_normalized` also take the weight and folded path
realizations of both paths. Assume the split twist fits both sources,
$d$ is unitary, $\sigma$ is irreducible and unitary, and $B$ is Cartan
paired. Use a nonzero complex additive parameter $u$ and positive block
measure parameter $m=|u|$. At `complexLebesgueScale u`, the determinant
signs and `complex_centered_tests` supply the two representation tests in
`complex_normalized`. This internal reduction gives `NormalizedProductsAt`
with base exponent `torusExponent P d`. It supplies the three scalar formulas
for the original tuple, existence of normalized meromorphic families and
their product law. `NormalizedProductsAt.specialize` applies to any such
families at an imaginary shift from that base exponent. The theorem assumes
the principal and geometric data above.
