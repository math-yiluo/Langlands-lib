# The Weyl integration formula in split rank at most one

`Langlands.RealReductive.WeylIntegrationRankOneStatement` specializes
`WeylIntegrationStatement` to groups satisfying `R.HasSplitRankAtMostOne`.
Every θ-stable Cartan subalgebra `𝔥` then has
`dim(𝔥 ∩ 𝔭) - dim(𝔞_G) ≤ 1`, where `𝔞_G` is the Lie algebra of the split
component. The connected real points hypothesis, the Cartan representatives
and compatible measures, and the integrability and integral identity are
those of `WeylIntegrationStatement`.

The identity integrates over the quotient `H\⁰G` of right cosets `H x`, with
orbit integrand `f(x⁻¹ h x)`. The summand for `H` weights the orbital integral
by the absolute Weyl discriminant and divides the resulting integral on `H`
by the order of its Weyl group.

The specialization is derived from Wallach, *Real Reductive Groups I* (1988),
§2.4.4, printed p. 63, in the form of §7.4.1, printed p. 243.
Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
