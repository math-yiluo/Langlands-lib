# Inflated tests on same-torus subgroups

Fix an actual subgroup inclusion $j:H\to G$ satisfying `Chart.Subsystem`
for the retained roots $S$. Use the ambient chart, a realized transport
$t$, a fixed rational position $v$ and any rational cut $d$. The subgroup
transport $s$ may be any restriction of $t$ to $S$. In particular,
`Chart.Subsystem.restricts` supplies one from the same hypotheses.

This is a consequence of the inverse image quotient in
`FacetSubsystemQuotient` and the inherited toral coordinates of
`FacetSubsystemExpansion`. It deals directly with the differential of $j$
and requires no pinning of $H$.

## Pullback and extension

`pullInflate` evaluates a function on the grade of $s$ via `pullEquiv`
on the inverse image lattice and is zero elsewhere. On that lattice the
class of a representative evaluates by `pullReduce`. Surjectivity of
this reduction makes inflation injective. By `include_pullReduce`, the
ambient reduction of the image of a vector in the lattice is its subgroup
reduction with the omitted root components set to zero. The two lattice
membership tests agree by definition. Thus `inflate_map` gives the pullback
of every ambient test by restricting its grade function along `includeGrade`.
Conversely, composition with `projectGrade` extends every subgroup grade
function to the ambient grade, since projection retracts inclusion.

## Orbits and support

`OnToralOrbit` specifies geometric conjugacy in $H$ to the toral vector
in the inherited expansion. Naturality of the adjoint action and of scalar
extension takes such an orbit into the ambient orbit. Under the prime,
rank and normalization hypotheses of `orbitDepth`, a character value of
valuation below $d$ therefore keeps the orbit outside the inverse image
lattice. All inflated tests vanish there.

If all character valuations are strictly greater than $d$, assume the ambient
compact model has `NilpotentSupport` for its grading. Apply that property
to the differential and use `include_pullReduce` again. The included
leading term then lies in the **ambient** nilpotent cone. Consequently,
subgroup tests agreeing on the inverse image of this cone agree on the
orbit after inflation. No identification with an intrinsic nilpotent cone
of $H$ is used.

## Testing correspondence over two fields

`pullCompare_iff_tests` compares two lattice vectors for a common restricted
table. Equality of their quotient classes under `pullCompare` amounts to
equality of the two included leading terms, by injectivity of `includeGrade`.
All complex grade functions take equal values on equal terms, and the
indicator of the second term detects equality. `tests_iff` uses the
restriction supplied by the first subgroup. For arbitrary rational subgroup
vectors the constant function one detects membership in the two lattices.
All ambient inflated tests agree exactly when both vectors are outside
or both are inside with corresponding subgroup classes.
