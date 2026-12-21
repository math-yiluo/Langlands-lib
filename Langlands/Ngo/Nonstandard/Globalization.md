# Globalizations and the reverse trace comparison

This is a conditional form of the passage from §8.8.7 to §8.8.8 of Ngô, *Le lemme fondamental pour les algèbres de Lie*. The fields and extension degrees used in these two steps play different roles.

## Globalizing one local problem

For a [paired place](PlaceFactor.md) $P$, `PairedPlace.Globalizes` requires scheme models of its two Picard actions over a common finite field. Using the fixed fields in the local data, the kernels of the component projections must give the prescribed neutral integral subgroups. The models must admit [supported global products](SupportedProduct.md) in every sufficiently large positive degree. This permits auxiliary curves and other global data to vary with the degree.

`matches_of_globalizes` applies `matchedLieIntegrals_of_supported_products` to this family. Its conclusion is the Lie integral identity for every pair of matching measures at $P$. The use of global cohomology in this step is confined to the good opens of the auxiliary globalizations.

## Comparing the original fibers

For two complexes on the original separated finite type scheme over a finite field, `GlobalizationsAt` asks for stable fiber identifications at a finite point $x$. Over every positive extension degree of $\kappa(x)$ it requires paired product presentations of the two scalar extensions as in [the reverse trace comparison](ReverseTrace.md). Every contributing place in such a product must admit its own globalization as above.

`GlobalizationsAt.localComparison` deduces the local Lie identities separately at those places. The product presentations thus satisfy `LocalComparisonAt`, and `arithmeticTrace_eq_of_globalizations` applies the reverse trace theorem to obtain equality of the two arithmetic trace functions over every finite extension. In particular the two arguments compose without a local integral or global trace equality among the assumptions. Construction of the scheme models, support and torsor realizations, and compatible product presentations for the Hitchin fibration remains a geometric problem.
