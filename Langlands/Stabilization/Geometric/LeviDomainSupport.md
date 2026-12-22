# Support on the central height domain of a Levi

Arthur, *A stable trace formula III*, §3, pp. 39–40, constructs the
global functions (3.10)–(3.12′) with one distinguished local factor.
The passage from local to global support involves both relative heights
and the central height domain of §1. This module derives the support
condition `GeometricTests.CompactSupportMod` for restrictions of such
products and their linear combinations, given local bounds on the
representatives. It concerns support only. Membership of particular
orbital functions in the image of these representatives requires an
orbital realization.

Let $M$ be a global Levi in $G$ and fix compatible central tori as in
`GlobalLeviEmbedding.Center`. For one global component $i$ of $M$,
`GlobalCentralTorus.factorImage` is the actual subgroup obtained from
points of the localized torus. `quotientHeight_factorImage` inserts one
central point with identities elsewhere and applies `centralHeight` to
the resulting tuple. Its height belongs to the image of the global torus
height space, so it vanishes in the quotient. `pi_factorImage` identifies
the product of the local subgroups with the range of `embedAt` by
choosing the preimages coordinate by coordinate.

`GlobalLeviEmbedding.SupportedProducts` asks that the function on this
component belongs to a single-place span. Each ordinary factor has compact
support modulo the indicated image. A distinguished factor satisfies
`SupportBoundsAt` from `ComponentSupport`, including control of the
ambient local heights after central translation. The subspaces used to
express membership may depend on the component. `SupportedProducts.heightSupport`
applies `singlePlaceSpan_projected` with the quotient by the common
central directions. Its required injectivity on the relative space
follows from `Center.eq_zero_of_quotientHeight`.

On the zero fibre of this quotient, `SupportedProducts.component` finds
a compact set of representatives inside `componentDomain`. Indeed, the
component domain is closed by continuity of total height and closedness
of the finite-dimensional central subspace. Central multiplication
preserves that domain. Thus after translating a support point into the
compact set in the full product, the representative still belongs to
the domain, and one can intersect the compact set with the domain.

Finally, `compactSupportMod_of_supportedProducts` takes a function on the
whole disjoint union of products satisfying this condition on each global
component. For each tuple of local indices, use the global lift specified
in the definition of `domain`. The inclusion of its summand is open, so
the closed support on the union restricts into the closed support on the
summand. By continuity of the subtype inclusion, that support lies in the
closed support on the corresponding full product. The disjoint union of
the compact representative sets is compact since there are only finitely
many tuples, by surjectivity from the finite global index set. This gives
the claimed compact containment modulo the common torus on the height
domain.
