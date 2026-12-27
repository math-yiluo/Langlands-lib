# The invariant trace of a fixed Levi block

This is the fixed-Levi calculation in Arthur, *A stable trace formula III. Proof of the main theorems*, (2.6), (2.8), (3.10) and (3.13). It starts with the family expansion of `LeviFamilyRows`. The local weighted forms $W_{v,L}$ and $E_{v,L}$ incorporate the constant terms of the local tests for $L$. The ordinary coordinate at the base label is $W_{v,M_v}$. The index used in every coordinate is the localization of the same ordinary global basis vector.

For $v\in V_{\rm fin}(G,M)$, `familyEpsilon` takes the linear difference
$$
c(G_v,M^v)\,(E_{v,G_v}-W_{v,G_v})
$$
restricted to the local domain $J_v$. Thus the volume conversion from the family expansion stays with the distinguished place. The definition gives coordinates of a function on the local distribution basis. Realization by tests is a separate hypothesis of the trace theorems.

`family_splits` uses three inputs. The coefficient satisfies the projected spanning condition of `LeviFamilySplitting`, the proper local Levi forms agree by lower induction, and the two ambient forms agree at archimedean places. `LeviFamily.difference` cancels every family consisting of proper entries. In a remaining family the ambient entry determines the unique distinguished place and every complementary factor is ordinary. `LeviFamily.omitted` eliminates the unwanted places. The finite-place part of this elimination uses the actual relative height projections.

`withFamily_localized` proves equality of the weighted difference and the localized epsilon value for the linear forms constructed by inversion in `LeviTerm.withFamily`. It holds on any span of products on which the `Allowed` condition holds for the generators. In particular it holds when each factor belongs to $J_v$. `family_localized` proves the result for previously given weighted forms, assuming ordinary splitting and the extended row prescription on the relevant generators. The latter prescription is inverted using `endoscopic_of_rows`.

For `withFamily_trace` and `family_trace` take the span of products with all factors in their local domains and with two factors in the chosen cuspidal spaces. Assume local representatives of the ordinary and epsilon values preserving cuspidality and the invariant trace input of `TraceExpansion`. `LocalLifts.invariant` then puts the localized function in the image of the cuspidal trace tests. Apply `hatInvariant_apply` with `geometricExpansion` and use the pointwise equality under the coefficient sum. This proves the identity for the fixed block with coefficients $a^M(\gamma)$. The calculation precedes Weyl orbit counting and imposes no separate finiteness assumption at each distinguished place.
