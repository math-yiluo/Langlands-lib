# Central averages of restricted tensors on a finite cover

Consider `RestrictedProductCocycleData` with finite coefficient group $A$, nonempty index set, local projections that are local homeomorphisms, base levels compact open almost everywhere, and lifted levels open almost everywhere. Use the adelic topology and a topological group splitting $e$ of the global cover as $P\times M$ with $P$ abelian. `kpTraceCoefficient` is the inclusion of $A$ into the centre of the global cover.

Under the local compactness, countability, separation and measure hypotheses of `exists_kpTrace_cover_tensor`, there are local central Haar measures $m_i$ and a nonzero constant $c$ with the following property. Take a continuous character $\omega$ of the centre of $M$ and a character $\chi$ of $A$ inverse to the restriction of $\omega$ through the second coordinate of $e$ on `kpTraceCoefficient`. Suppose the local tests $f_i$ are continuous and compactly supported, transform by $\chi$ on the coefficient group, and outside a finite set are one on the lifted level and vanish off the inverse image of the base level.

The restricted tensor of `KPPlaceSetRestrictedTensor` is continuous and compactly supported. Its split average, centrally averaged against $\omega$ at the second coordinate of $e(\mathrm{coverMap}(x))$, equals
$$c\prod_i\int_{Z_i} f_i(zx_i)\omega_i(z)\,dm_i(z),$$
where $Z_i$ is the local centre and $\omega_i$ is `kpTraceCentreCoordinates.restriction`.

For `kpTrace_tensor_tail`, pull $\omega$ back to the full centre. By `single_tail`, almost everywhere this character kills the central part of the lifted level. Write a central element over the base level as its coefficient times the section of its projection. The section lies in the lifted level and is central because the coefficient is central. On multiplying by an element of the lifted level, the coefficient factors in the test and character cancel. Outside the base level the test is zero by the support condition. This proves the indicator identity required by `exists_normalized_product`.

Both the local and the global projections are proper by `Global.isProperMap_groupHom_of_finiteKernel` since they are surjective local homeomorphisms with finite coefficient kernels. Apply `kpTraceProjectedProduct.global` and `exists_normalized_product` using these projections, the quotient property of `coverMap`, `coverMap_mem_center_iff`, and the product formula `IsGenuineLocalFactors.restrictedTensor_coverMap`.
