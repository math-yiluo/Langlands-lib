# Complex principal data and wall tests in every chamber

`PinnedPath.ComplexPrincipal` uses a closed intertwining graph from the
inducing representation $\sigma$ to one inner normalized principal series
with unitary irreducible coefficient $\tau$. The exponent in the graph and
the circle action on the refined coefficient use the original tuple of
complex characters. The comparison lift from the refinement to the fine
source has representative one. In type D, whenever some real Lie algebra
matrix has a nonzero entry at $(i,i^{\mathrm{rev}})$, the level exponents
of the fine source $L$ at $i$ and $i^{\mathrm{rev}}$ must agree. This
condition is vacuous in the other types. Each lexicographic refinement
has complex root charts and bases retaining the outer root vectors.

This is an internal sufficient condition for the wall tests in the complex
case of the smooth product construction. The ambient and refined paths can
have different endpoints. `WeylLift.refinementAt` keeps the split and Levi
identifications when the outer regular element changes.

Both wall results take coarse and fine pinned paths with their weight and
folded path realizations. They require the fine source $L$ to have full
split center and the split twist to fit both $L$ and the coarse source
$C$. The tuple of characters is unitary, the additive parameter
$u\in\mathbb C^\times$ is nonzero, and the block measure parameter $m$
can be any positive real number.

`complex_principal_walls` uses the centered
tuple on both diagonal parameters. Centering preserves the inner exponent
and all circle values, so the same graph and coefficient work. At a crossing
out of the chamber of $X$, the refined angular spectrum uses the comparison
at $X$. Its trace and rank-one models give the refined root conditions.
`matches_torus_at` matches the product on the projected ray with the coarse
spectrum, using the vanishing of the centered outer exponent.

For a unitary irreducible inducing representation, `complex_centered_tests`
then applies the principal wall transfer. The refined coordinate factor
$\sqrt{2}$ multiplies the complex scale to give `complexLebesgueScale`.
The further equality $m=|u|$ enters the application `complex_normalized`.
