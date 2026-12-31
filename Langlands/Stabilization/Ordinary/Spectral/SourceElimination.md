# Elimination on products of supported source tests

This is an application of `MinimalProducts.eliminate` to the local tests
in `SourceProducts`. It treats the passage from restricted vanishing to
vanishing on a product span in Arthur, *A stable trace formula III. Proof
of the main theorems*, §5, Corollary 5.2, pp. 71–73, in the minimal Levi
case. All assertions concern a single spectral label and radius.

For a product map into a discrete level, `SourceProducts.Fibres` requires
that the stable kernel of the model be detected by regular stable sums.
It also requires regular orbital normalizations, local stable spectra as
in `SourceFactor.Stable`, and factorization of the lifted orbital integrals
against the specified ordinary local rows in each free height. Applying
`SourceProducts.lifted` and `MinimalProducts.supports_stable` gives the
local supports needed for elimination.

The restricted subspace requires membership in the global single-zero
space and a local double zero somewhere among the finite factors, with
the span taken as in `MinimalProducts.restricted`. For the stable case
the global single-zero condition is intersected with instability before
taking the span of products with the additional double zero.

Under `ProductDescent`, `difference` extends the vanishing of the
difference slice on this restricted space to the entire product span.
The proof uses the empty family of rows, whose common kernel is the whole
space. `stable` uses `Fibres` and `Model.unstable_eq_rows` to extend stable
vanishing to the intersection of the product span with the unstable
space. This permits cancellation between different products. Both proofs
obtain the local spectra from `ProductDescent.spectra`.

The last two results admit tests from an earlier level. If the enlarged
test belongs to the product span, then `mem_differenceSpan` places the
original test in `differenceSpan` given `FiniteTransportAt` on the
restricted space. `mem_stableSpan` gives the corresponding membership in
`stableSpan` with `Fibres`, restricted stable transport and instability of
the enlarged test. The proof exhibits the finite product data with the
remaining factors at `none` and uses `MinimalProducts.restricted_eq` to
identify the subspace for transport. These statements leave the analytic
estimates and transport in `FiniteTransportAt`, the local descent and
orbital data, and coverage by enlarged product spans as inputs.
