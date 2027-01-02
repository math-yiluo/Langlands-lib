# Full split linear root homomorphisms

`RootModel.FieldRootGroups` requires continuous homomorphisms from
$\mathrm{SL}_2(K)$ for the positive absolute coroots of a matrix group
over an `RCLike` field $K$. It asks for exact triangular images with an
embedded upper coordinate, preservation of the unitary condition into the
maximal compact, and the matrix coroot formula on the diagonal. Its complex
specialization is `ComplexRootGroups`.

`linear_groups` supplies the homomorphisms for a general linear realization
with identity map to units and dagger given by conjugate transpose, assuming
a standard Levi with full split center and a `RootModel`. For
$\alpha=e_i-e_j$ with $i<j$, `linear_ray_single` tests nonzero entries at
$e_i$ and $-e_j$ in `ray_entry_pos`. The two strict inequalities force row
$i$ and column $j$. This works for any regular element prescribed by the
model's level.

`linearCoordinate` reads that entry. The square-zero exponential in
`FlagPair.exp_single` agrees with the upper element of `LinearSL2.embed`.
The full matrix Lie algebra is closed under scalar multiplication and
dagger exchanges the two triangular elements with conjugated parameter.
Thus `RayCoordinate.images` gives both images. The compact and diagonal
formulas follow from the corresponding formulas for the embedded two by
two block, with exponents $1,-1$ at $i,j$ and zero elsewhere.

Over $\mathbb C$, `linear_planes` assumes the frame reads the defining
matrices. Full split center gives trivial action on all cocharacters, so
`SplitShape.linear` and `ComplexRootGroups.exists_planes` yield one choice
of Cartan-paired bases with the signed plane comparisons.
