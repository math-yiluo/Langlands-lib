# From support on the good open to local Lie integrals

This is a conditional form of the implication in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–7, using the [scheme product presentations](GlobalProduct.md) and the local hypotheses of [product descent](ProductDescent.md).

## Comparing the global fibers

`GoodOpenData` consists of a separated finite type scheme $X$ over a finite field, two bounded constructible complexes $C,F$ with invertible coefficient prime, and the following geometric data.

* An irreducible affine open $U$ is smooth of fixed relative dimension. Both complexes have lisse ordinary cohomology on $U$.
* At every finite point of $U$, the ordinary cohomology sheaves satisfy [the torsor comparison](Transverse.md). In particular this requires Frobenius-equivariant stalk realizations for the two actions and a finite surjection of their neutral groups.
* On a [support cover](SupportRestriction.md) of $X$, each perverse cohomology object on each side has a supported lift. The ambient field of the cover can be finite or geometric, with coefficient prime invertible there too.

`GoodOpenData.comparison` applies [arithmetic comparison](ArithmeticComparison.md) to obtain common semisimplifications in all perverse degrees. In particular, the trace functions of $C,F$ agree at all rational points over all finite extensions. For any finite point $x$ on $X$, `GoodOpenData.localPowerTrace_eq` uses points above $x$ in every degree divisible by its degree to compare all positive powers of local Frobenius.

A `TracePair` supplies two global product presentations over one extension $E$. `TracePair.Realized` requires data as above over $E$ and [stable fiber identifications](StableFiber.md) of both global actions at a common finite point $x$. In the rational specialization $x$ has degree one. Only the conjugacies are needed, so the comparison also allows higher degree points equipped with the indicated identifications. The point need not belong to $U$. Transferring the power traces across the isomorphisms gives `Realized.powerTrace_eq`. Its first power gives equality of stable traces.

## Local consequence

`matchedLieIntegrals_of_supported_products` fixes the paired local data of `matchedLieIntegrals_of_global_traces`, including the local scheme models and the neutral kernel hypotheses. For each sufficiently large positive degree assume a realized pair over an extension of that degree. Its stable traces agree by the calculation above. Product descent now compares the local stable masses and descends the equality to the original paired Lie integrals. The global presentations, good open and coefficient prime can vary with the degree.

The argument still requires construction of the local models and the globalizations, the geometric support theorem in the required form and the identifications with the stable Hitchin cohomology. It does not assert their existence or the unconditional fundamental lemma.
