# Holomorphic Schwartz preimages from a surjective refinement

Let \(S\) be a minimal refinement of a parabolic pair \(P\), and work on a
finite central cover of the common ambient group. A Levi intertwiner is
given with a bound by finitely many compact right-derivative seminorms.
Assume its induced compact map is surjective and the two inducing actions
are isometric, with Hilbert inducing data for \(S\) and Banach inducing
data for \(P\).

`refinedLeviFamilyQuotientOfSurjective` equips the lifted maximal compact
group with normalized Haar measure and applies
`inducedFamilyCompactRightInverse` to the compact map. The resulting section
is independent of the complex induction parameter. Together with the
induction-in-stages map, it gives a split quotient of induced families.

For admissible unitary inducing data on \(S\),
`hasHolomorphicSchwartzPreimages_of_refinedLeviSurjective` applies
`hasHolomorphicSchwartzPreimages_of_coverInducedFamilyQuotient` to this
quotient and to the minimal case. The map on the source generator preserves
compact finiteness, and the continuous linear section lifts each target
vector before applying the holomorphic Schwartz preimage map.

This implements the quotient passage in Bernstein–Krötz,
*Smooth Fréchet Globalizations of Harish-Chandra Modules*, §11.3,
proof of Theorem 11.5 and Theorem 11.6, p. 49. The regularity of the Levi map
and surjectivity of the induced compact map are explicit hypotheses.

Literature ID `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`.
SHA-256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
