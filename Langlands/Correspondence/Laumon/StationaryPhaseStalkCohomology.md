# Concentration of the Fourier stalk factors

Laumon's stationary-phase proposition compares the cohomology of the
generic Fourier monodromy and the cohomology at the supporting stalks of
the vanishing cycles. The product gives the chart-stalk vanishing in each
degree where the target stalk cohomology vanishes.
[Laumon (1987), Proposition (2.3.3.1), p. 161](https://www.numdam.org/item/PMIHES_1987__65__131_0.pdf#page=32)

`InfiniteFourierStalkCohomologyReductionStatement` works over a finite field
`k` with a prime `ℓ` different from its characteristic, any additive
character `ψ : AddChar k (PadicAlgCl ℓ)`, and a bounded constructible complex
`K` on the source affine line with `Profinite.padicAlgClRingObj ℓ`
coefficients. It assumes `IsInfiniteFourierStationaryPhase ℓ ψ S K`. For each
degree `n` in which the stalk cohomology of `infiniteFourierTargetNearbyCycles`
vanishes, the stalk cohomology of `infiniteFourierChartVanishingCycles`
vanishes in the same degree at every point over `finiteFourierTargetPoint k`.

The empty open is a lisse open for every cohomology sheaf of `K`. The product
for that open contains every point of the chart over the strict residue point.
The projection to a fixed factor has a section given by lifting the identity
at that factor and zero maps at every other factor. Applying the derived
coefficient-sections and cohomology functors preserves the retraction. If the
target stalk cohomology vanishes, the retraction factors the identity of the
chart stalk cohomology through a zero object, so it vanishes as well.
