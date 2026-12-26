# Invariant elliptic coefficients by Levi induction

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–20, (2.1), compares the invariant elliptic coefficients under a
$z$-extension by induction on proper Levi subgroups. The expansion used
is *A stable trace formula I. General expansions*, §2, pp. 32–34,
(2.10) with $V=S$.

`InvariantLeviTransportStatement` concerns any `LeviTraceSystem` over a
number field at a fixed finite set of places. Each pair has an extension
by an induced torus, the inverse image central torus, the pulled back
central character, and transported tests and bases. The corresponding
proper Levi terms have smaller derived dimension on both sides.

Assume the two noninvariant expansions with finite evaluated supports,
the identity of the original trace distributions on admissible tests,
the weighted orbital integral identity on each proper Levi, and
`CentralTracePair.Extraction` at every pair. The last hypothesis fixes
support, admissibility reflection and local variation. The Weyl ratios
are the orders of the Levi Weyl groups divided by the ambient orders.

The first assertion is the induction step. At a fixed pair assume
equality of the transported ordinary elliptic coefficients at each of
its proper Levi pairs. Then the invariant elliptic forms of the given
pair agree on all admissible tests under pullback.

The second assertion removes the induction hypothesis. At every pair
both the invariant form identity and

$$
a_{\rm ell}^G(\gamma_S)
=a_{\rm ell}^{H}(\widetilde\gamma_S)
$$

hold, the latter on all ordinary labels with the elliptic inputs
extended by zero outside admissibility. Neither assertion requires
the global endoscopic comparison for the ambient group. This statement
is conditional on the indicated analytic inputs and on the specified
geometric models.
