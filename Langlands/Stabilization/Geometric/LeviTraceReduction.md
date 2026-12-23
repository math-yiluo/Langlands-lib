# From parabolic splitting to traces on Levi groups

This is a conditional deduction of the two formulas in Arthur, *A stable
trace formula III*, Corollary 3.3, pp. 41–42. The source of the product
identities is §2, pp. 22–26, and the epsilon products are those of §3,
pp. 39–41. `LeviTerm.toCase` and `LeviEndoscopicTerm.toCase` use exactly
the group, central data, places, tests, basis and coefficients already in
the corresponding parabolic summand. The latter construction uses the
auxiliary extension $\widetilde M'$.

## Invariant difference

`ParabolicTerms.sub_par_trace` proves
\[
 I_{\rm par}^{\mathcal E}(t)-I_{\rm par}(t)
   = |W(M)|^{-1}\widehat I^M(\varepsilon_M(t))
\]
on the span `twoPlaceZero` for the supplied cuspidal spaces and local
vanishing conditions. For each generating product, `sub_par_reduction`
uses the splitting tables, the constant term factorizations and lower
comparison to eliminate terms away from the orbit of $M$. The orbit
calculation gives the inverse of the index of the internal Weyl group in
the stabilizer. `relative_surjective` applies `RelativeHeightSurjectivity`
to the two reductive components in the Levi embedding. This allows
`LocalComparison` to eliminate finite places with nontrivial kernel in
addition to the archimedean places. `places` indexes exactly the remaining
places. `LocalValues` identifies the ordinary factors and the weighted
values on the epsilon domain. `sub_par_epsilon` gives the coefficient
identity on the span. `LocalLifts.invariant` supplies a representative on
which `hatInvariant_apply` gives the same coefficient sum.

## Stable distribution

`ParabolicTerms.stablePar_trace` assumes quasi-splitness and proves
\[
 S^G_{\rm par}(t) = |W(M)|^{-1}\sum_{M'}\iota(M,M')
   \widehat S^{\widetilde M'}(\varepsilon_{M'}(t))
\]
on the intersection of this span with the kernel of the product transfer.
On each unstable product use a place $u$ where the transferred factor
vanishes. `stablePar_reduction` implements the principal and nonprincipal
alternatives with this $u$. `auxiliarySum_elliptic` uses the additional
descent input of p. 26 to restrict the places separately for each datum.
`stablePar_epsilon` and `LocalLifts.stable` pass to the intersection with
the transfer kernel. The kernel inclusion for the principal datum ensures
that a missing weighted factor has zero complementary product. Apply
`hatStable_apply` separately for each auxiliary group and keep the weight
$\iota(M,M')$ in the finite sum.

## Scope

The results take as inputs the Weyl and Levi position data, binary
splitting identities and their normalizations, support, conjugacy and
comparison hypotheses, local lifts, product evaluations, and the
geometric expansion and splitting hypotheses of `OrbitalTraceValues`.
In particular the smaller-group trace expansions and the local statements
about singular distributions are not proved here. The hypotheses on the
factors are imposed on generating products. Neither (2.8) and (2.9) nor
the coefficient sums in the proof of Corollary 3.3 are assumed as inputs.
