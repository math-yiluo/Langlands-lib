# Proof of the adelic box product

`similitudeAdelicBoxProduct` applies `similitudeSplitOrbitalProduct` to a finite family indexed by `Option R`. The `none` coordinate is the entire infinite adelic group. The `some` coordinates are the local groups at the retained finite places.

The projection to these coordinates has a continuous multiplicative section. Expand the joint infinite component into its local components and insert them together with the retained finite coordinates by `finiteSetInsertion`. Injectivity of the infinite completion map gives the section property and identifies the kernel with `awayKernel` for the union of all infinite places and $R$. The section commutes with this kernel. Thus `splitMulHomeomorph` supplies a product decomposition. Its inverse preserves the original local components on the kernel side outside $R$. These components determine kernel elements, so local compatibility of the twists and compatibility at infinity identify the adelic twist with the product twist.

To see uniform integrality of the levels, include an element of any finite level at just its own place. Its finite part lies in the compact product of the levels. Thus each level lies in the corresponding local image of that compact subgroup. Uniform integrality gives compactness of the subgroup of the kernel satisfying the levels away from $R$ and allows the local twisted coset conditions to be combined there. Openness follows by pulling back the open product of all finite levels, since the kernel has trivial components at $R$.

For the ambient measure, extend the retained sets by the whole local groups elsewhere. The finite box is measurable by countability of the finite places. Pull back its product with the infinite set along the adelic splitting. The two product measure identities of `SimilitudeTensorLevel` compute the volume as the product of the retained measures, including the joint infinite measure.

The split orbital formula now applies. Rewriting the box conditions, indicator and products over `Option R` yields exactly the claimed identity.
