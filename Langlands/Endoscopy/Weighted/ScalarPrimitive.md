# Geometric Lie lattices and primitive vectors

Let $K/F$ be an extension of nonarchimedean local fields with compatible maps
of valuation rings, and write $E$ and $L$ for the respective separable closures
of $F$ and $K$. Suppose the given $F$-algebra map $j:E\to L$ is surjective and
identifies the sets of elements of nonnegative valuation. For a smooth integral
model $B$ of an affine group $G$ locally of finite type over $F$,
`LocalModel.transportedLattice` is the image of the geometric Lie lattice
in the Lie kernel of $G$ over $L$ via $j$.

`geometric_iff` compares a tangent point over $E$ with a tangent point of
$G_K$ over $L$ when their underlying points of $G$ over $L$ coincide.
Membership in the two geometric lattices is equivalent.

* A finite expression in terms of integral rational Lie vectors over $F$
extends termwise using `rationalExtension_mem` and
`rationalExtension_coefficients`. Integrality of the coefficients is preserved.
* Conversely, `LocalModel.integralCoordinates` allows sums and integral scalar
multiples in the original geometric lattice to be checked coordinatewise.
Surjectivity of $j$ and reflection of integrality give the corresponding
closure properties in the transported lattice. The image of each rational
integral vector over $K$ belongs to it by `induction_baseChange`. In the
pure tensor case the coefficient from the valuation ring of $K$ has
nonnegative valuation in $L$ by `algebraicExtensionAddValuation_base_unit`
for a nonzero coefficient and by the valuation of zero otherwise. Taking
finite sums with integral coefficients now gives the reverse inclusion.
Injectivity on Lie kernels reflects membership back to the original point.

`primitive_baseChange` applies this equivalence to all scalar multiples of a
vector. Every scalar over $L$ has a preimage over $E$, and integrality of
the two scalars agrees. Thus the intersection of the extended line with the
geometric lattice still consists exactly of integral multiples of the vector.
