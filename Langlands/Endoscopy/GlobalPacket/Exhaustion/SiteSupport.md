# Stable support at one simple site

`SiteSupportStatement` gives a criterion for the stable component at an
absent linear parameter to vanish on symmetric tests. It is a derived step
in the comparison for Arthur, *The Endoscopic Classification of
Representations*, Theorem 1.5.2, pp. 45–46, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*, Theorem
2.5.2, pp. 34–35. The criterion combines the two level identities in
`AtParameter` with the Library's finite probes and lower rank tests.

Fix a comparison at parameters on a spectral expansion and a framed simple
family with the lower rank hypotheses. For the chosen site and arithmetic
source, assume the following data.

* For every absent parameter there are finite `SiteProbes`.
* The selected Levi data satisfy `LowerInducing` at each permitted level.
* Each proper endoscopic row at an absent parameter admits `StableFactors`
  with the symmetries of the specified product data.

Assuming the stated probe, correction, grouped component, factorization,
product, cancellation, induction and residual support results, these data
give `StableSupport` on the site's spectral display. They also give
`AbsentTransfers` for every choice of principal matching and the resulting
combined rows. This last predicate asserts transfer at absent parameters
for each `LocalPacket M` with empty ambient multiplicity copy type `M.C`,
component group annihilated by two and the stated factorization of the
active weights at every level containing both `G.X.V` and `M.S₀`.
Local occurrences can still exist. The lift orbits are indexed by `M.C × M.Γ`
before any local selection. The argument allows cancellation within a
component. The hypotheses include the arithmetic compatibility of the
lower contributions and the trace identities on the probes.
