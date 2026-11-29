# Complexified scalar extension at the infinite places

`complexifiedPlaceAlgebra F v` equips `ULift ℂ` with the `F`-algebra structure
from the map `F → F∞ → ℂ`. Here `F∞` is the infinite adele ring and the
second map is `complexifiedAdeleEvaluation F v`. A complexified place `v`
chooses the single complex coordinate of a real place or one of the two
complex coordinates of a complex place. The universe lift puts the
coefficient field in the universe of `F` for group scheme applications.
`ComplexifiedPlaceTensor F L v` is `ULift ℂ ⊗[F] L` with this `F`-algebra
structure and with scalars restricted to `ℂ`.

For a finite-dimensional `F`-vector space `L`,
`complexifiedAdeleTensorCoordinates F L` is a `ℂ`-linear equivalence
from `ℂ ⊗[ℝ] (F∞ ⊗[F] L)` to the product of `ComplexifiedPlaceTensor F L v`.
On the left the inner tensor product is viewed as a real vector space
through `realAlgebra F`. The construction extends one finite `F`-basis
of `L` to `F∞` and to each place field. It commutes the outer tensor
product with the finite product of basis coordinates using
`TensorProduct.piRight`, applies `complexifiedAdeleCoordinates` in each
basis coordinate, and groups the resulting coordinates by place.

The pure tensor formula sends `c ⊗ (a ⊗ x)` at `v` to
`ULift.up (c * complexifiedAdeleEvaluation F v a) ⊗ x`. It follows
from the basis coefficient formula for scalar extension and the
pure tensor formula for the coefficient algebra equivalence.
`restrictedBaseChange` extends a linear map to a coefficient algebra
and then views it over another scalar ring acting through that algebra.
`complexifiedAdeleTensorCoordinates_natural` shows that extending
an `F`-linear map in the source agrees, in each coordinate, with
extending it to that place field. The proof uses the pure tensor
formula in both tensor factors and extends it by additivity.

For an `F`-Lie algebra `L`,
`complexifiedAdeleTensorCoordinates_lie` proves bracket preservation
at each coordinate, using the scalar extension brackets. The proof
reduces by bilinearity to a pair of pure tensors in both tensor products.
On those tensors the two brackets agree by multiplicativity of
`complexifiedAdeleEvaluation` and commutativity of complex scalar
multiplication.
