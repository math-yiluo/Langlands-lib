# Two-place trace representatives of the epsilon values

The proof of Corollary 3.3 in Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 40–42, evaluates the trace distributions on orbital functions that are cuspidal at two places. The module provides test representatives of the values on the global basis under local lifting and product evaluation hypotheses.

`EpsilonData.localized` evaluates `transform` at the localizations of the global basis elements. The data `LocalLifts` use a product map to the trace test space for each possible distinguished place. Its factor spaces can therefore impose the appropriate support conditions on the distinguished and ordinary factors separately. The basis distribution on such a product must be the product of the given local orbital evaluations. Each local value must admit a test representative, cuspidal whenever the source is cuspidal there. This applies to the ordinary map away from the distinguished place and to the epsilon map at that place on its specified domain.

`product_mem_image` expands the transform on a product satisfying `Allowed` and the two-place condition. A summand outside the local domain is zero. For each other summand choose the distinguished representative and ordinary representatives. Their product retains both cuspidal places. Its global evaluations are the required summand by separating the distinguished factor of the finite product.

The image of `TraceProducts.cuspidal` under the family of basis evaluations is a submodule. Hence the conclusion extends to the span of the products by `LocalLifts.represent`, without needing a linear choice of local representatives. `LocalLifts.invariant` and `LocalLifts.stable` use the spanning theorems for the actual intersections of test spaces. In the stable case the transfer kernel condition on the ordinary maps is needed only for the principal datum.

The result prescribes evaluations on the specified basis. The construction of the local tests, admissibility of their products and the product law for the basis distributions are inputs.
