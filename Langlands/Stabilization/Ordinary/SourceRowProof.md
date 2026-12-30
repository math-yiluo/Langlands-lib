# The ordinary source row on the height domain

`Langlands.Stabilization.Ordinary.HeightRows.sourceRow_eq_sum` proves
`SourceRowStatement` in `Langlands.Stabilization.Ordinary.HeightRows`.
It identifies the source row on an arbitrary tensor test with the sum over
`sources D V j` of `factor D V j x` times the normalized orbital integral of
`sourceRealize T V harch f` at `x`. This is the representative formula described
in [HeightRows](HeightRows.md), in the coordinates of the supplied local
transfer factors, before the change of normalization in Arthur's (4.9).

## The indexing of the matching sum

`PlaceMatching.product_eq_sum` expands the tensor product of the row forms
as a sum of products of normalized orbital forms. This gives a sum over
**blocks**, with all infinite places grouped into one block. `packSource`
collects the infinite coordinates of a tuple indexed by **places** and
retains the individual finite coordinates. Since `harch` includes every
infinite place in `V`, this is a bijection. At infinity the transversal
`InfiniteData.sources` is itself a product of the chosen local transversals.
Thus `mem_packSource` identifies precisely the two finite sets of summation.
Splitting the products by `prod_blocks` and `prod_places` gives
`coefficient_packSource`, since `InfiniteData.factor` is the product of the
local factors at infinity.

## Evaluation on a product of orbits

For each summand the local transversal property `in_image` gives the image
relation at every place. The row is relevant, so its target tuple belongs
to the auxiliary height domain. `heightImage` uses `ImageCompatible T` to
put the source tuple in `Z.domain`. By `sourceConj_eq` and `domain_normal`
all its conjugates still belong to this subgroup. Thus `extendDomain` on
these conjugates evaluates the realization itself.

For a pure tensor over the blocks, `sourceRealize_tprod` writes that value
as the joint test evaluated on the infinite conjugates times the product
of the finite tests on their conjugates. The infinite restriction is
`InfiniteData.restrictOrbit` by definition. The finite restriction agrees
with `LocalTestData.restrictOrbit` by quotient induction, evaluating at
`g⁻¹ x g` on a representative `g`.

`orbital_tprod` applies [integral_blocks](HeightRowIntegrals.md) to these
restrictions. The input `a.joint.converges` supplies joint integrability
at infinity and `(a.atPlace v).converges` supplies it at each finite place.
`SigmaFiniteQuotients` provides σ-finiteness on each coordinate. The
measures are exactly `(a.atPlace v).measures.quotient` in both the row
and `sourceClassical`, with their product at infinity in `InfiniteData.quotient`.
The joint test may depend on all the infinite variables together.
The product of the local square roots of the absolute Weyl discriminants
splits in the same way. Multiplying by `sourceWeight` therefore gives the
product of the normalized forms in `a.family.orbitalAt`.

Finally `orbital_realize` takes the linear map sending a test to its
realization restricted to these conjugates. Tensor induction extends
integrability to scalar multiples and sums. This permits `integrateForms`
to express integration as a linear functional. The pure tensor identity
then identifies the two linear forms by `PiTensorProduct.ext`.
`Finset.sum_equiv` transports the resulting identity term by term along
`packSource` with `a = D.ordinary`.
