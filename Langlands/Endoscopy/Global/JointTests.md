# Joint smooth tests at infinity

Arthur, *A stable trace formula I*, §1, pp. 13–14 and §4, pp. 61–62,
uses tests on products of local groups in the construction of transfer.
The archimedean part of this construction needs a single smooth test space
on a product. Here the groups are taken before imposing any height
condition, with the central actions from [LocalTests](LocalTests.md).

For `A : InfiniteData F` a component label chooses one component at each
infinite place. `A.Points j` is the product of their rational points over
the corresponding completions. A plot in it has one real parameter manifold
and is smooth in every factor in the regular-coordinate sense of
[AffinePointCoordinateSmooth](../../GroupScheme/AffinePointCoordinateSmooth.md).
`A.smooth j` requires the composite with every such plot to be smooth.
In particular, a plot may vary all factors at once.

The space `A.componentTests j` additionally imposes the following conditions.

* Left and right translates by the product of the chosen compact subgroups
  lie together in a finite-dimensional subspace.
* For all tuples of central elements,
  \(f((z_w x_w)_w)=\big(\prod_w\chi_w(z_w)^{-1}\big) f(x)\),
  using the indicated central embeddings.
* Every point at which the test is nonzero has a central translate in one
  fixed compact subset of the product.

`A.Test` collects these tests on all component tuples. `A.pure` sends
individual local tests to their product. Smoothness follows by multiplication
after composition with the plot, and the product of the local compact
sets witnesses the support condition. For compact finiteness,
`biFinite_product` takes the tensor product of finite-dimensional spaces
containing the local translates and maps it into functions by pointwise
product on pure tensors. Each translate belongs to the range of this map.
The construction requires no spanning assertion for such products in the
joint smooth space.
