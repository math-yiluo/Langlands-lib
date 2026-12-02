# Gelfand's criterion for a level Hecke algebra

`LevelHeckeGelfandStatement R L` concerns a subgroup `L` of a group `G` and a
commutative ring `R`. Suppose an involution `ι` of `G` reverses multiplication,
carries `L` into itself, and maps each `g` into `L g L`. Then the product in
`LevelHeckeAlgebra R L` is commutative. The theorem
`LevelHeckeAlgebra.mul_comm_of_antiInvolution` proves the proposition.

## Proof

The function on `G` obtained by evaluating a Hecke element at `gL` is invariant
under multiplication by `L` on either side. It therefore takes the same values
at `g` and `ι g`. The convolution formula `heckeMul_apply` computes `(b * a)(z)`
as the sum of `b(x) a(x⁻¹ z)` over the support of `b` in `G/L`, with `x` a chosen
representative of a coset.

Send `xL` to `yL` with `y = ι(z) (ι x)⁻¹`. At this coset, the summand of
`(a * b)(ι z)` is `a(y) b(y⁻¹ ι(z))`. The two factors equal `a(x⁻¹ z)` and
`b(x)` respectively. Changing representatives within either coset leaves these
values unchanged by invariance under `L`. Preservation of `L` and involutivity
show that the coset map is injective, with inverse given by the same construction
using `z` in place of `ι z`. It thus bijects the indices with nonzero summands,
which lie in the two finite supports. Commutativity in `R` gives equality of the
sums. Finally `(a * b)(ι z) = (a * b)(z)` by double-coset invariance.

This is the Gelfand argument for the coset convolution in
`Langlands.Shimura.LevelHeckeAlgebra`. The proof uses the convolution formula
directly for arbitrary groups and subgroups.
