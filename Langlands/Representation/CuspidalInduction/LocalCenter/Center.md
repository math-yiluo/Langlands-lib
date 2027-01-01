# The center and its idempotents

`Z κ K` is Mathlib's `CategoryTheory.CatCenter` of the smooth category
`Langlands.Parahoric.Coefficients.S κ K`, with carriers in the maximum of
the coefficient and group universes. It consists of natural endomorphisms
of the identity. The linear category gives its algebra structure over the
field, and naturality yields commuting products. `value z N` is the
underlying linear map of the component at `N`.

`selections` is the order isomorphism from selections to subsets of the
actual quotient `SmoothRep.IrreducibleIsoClass`. This uses the isomorphism
criterion and existence of representatives in `Smooth.IrreducibleRealization`.
`Sel.finite_iff` uses finite images in both directions to identify
finiteness up to isomorphism with finiteness of the corresponding subset.

For compact groups of invertible pro-order, `idempotents` identifies
selections with central idempotents. The forward construction `Sel.center`
uses `Sel.selector` for naturality. By `Sel.center_range` and
`LocalCenter.Action`'s `Sel.range_eq_iSup`, its range is the sum of the
entire selected isotypic components on each smooth module. `Sel.center_unique`
uses naturality against endomorphisms and `Central.unique` to prove
uniqueness with these ranges.

In the reverse construction `selectedBy` retains the simples on which
the component is identity. A nonzero component on a simple is injective
by Schur's lemma, hence equal to the identity by idempotence. This argument
works over the given field without a splitting assumption. `simple_ext`
then proves equality in the center by using naturality on all morphisms
from all simples and `Components.ext`. The two maps are inverse by these
tests and nontriviality of simples. `proPIdempotents` specializes the
classification to compact groups with finite continuous quotients of
$p$-power order and $p$ nonzero in the field, by `Compact.ProPOrder`.

The empty join and meet give zero and one. For two selections the meet
gives the product and the join gives the sum minus the product. The proofs
again test on simples. The order criterion `Sel.le_iff_center` is absorption
under multiplication. Thus the binary and nullary rules compute all finite
joins and meets, and finite selections are closed under binary joins by
union of finite representative sets and under taking smaller selections
by `Sel.Finite.mono`.
