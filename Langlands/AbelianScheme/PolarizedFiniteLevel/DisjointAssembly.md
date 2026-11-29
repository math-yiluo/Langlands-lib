# Polarized abelian schemes over disjoint open covers

The disjoint gluing of the local group schemes has smooth, proper and
geometrically connected structure morphism by Zariski locality. Pointed
morphism rigidity makes inversion multiplicative, so the resulting group
carries the abelian-scheme structure with its original group law.
`DisjointAssembly.componentIso` recovers each original abelian scheme as the
actual base change to its open chart.

Over a quasi-separated base, the assembled abelian scheme has a chosen
Picard-zero dual. Each local map is transported through the component
isomorphism and then expressed as a morphism to the restriction of that
dual. The disjoint group Hom comparison assembles these morphisms.
`DisjointAssembly.pullback_polarizationMap` identifies the restricted map
with the original local map under dual transport.

For polarization, the existing Zariski locality theorem uses inclusions of
opens. `DualWitness.isPolarization_of_openCover` applies it to the images of
the cover maps. Pullback along the inverse of the isomorphism to an image
preserves the local polarization, and coherence of the dual comparison
identifies the result with restriction to the image. This proves that the
assembled map is a polarization whenever the local maps are polarizations.
