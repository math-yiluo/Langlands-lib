# Proof of transport of measures for U(n−1,1)

`Langlands.RealReductive.Bridge.clozelNoncompactMeasures` proves `ClozelNoncompactMeasuresStatement` by pushing the ambient measure to `⁰G` along the continuous group isomorphism `clozelNoncompactUnitaryZeroGroupEquiv`. The Haar property is preserved. The underlying group element of the image of `g` is `g` itself, so change of variables in each vector integral preserves integrability and the integrated operator, hence also its trace.

Apply `twistedOrbitalEquiv` with identity twists to push forward the centralizer and quotient measures along the induced equivalences. This gives compatibility with the ambient measure and equality of orbital integrals. The centralizer isomorphism preserves the Haar and right invariance properties. The preimage of the whole centralizer is the whole source centralizer, giving the required equality of masses. These arguments apply to every supplied trace density.

This comparison concerns the orbital integrals in Clozel (1991), §3.4, printed p. 118, (3.19) and Corollary 3.11. The paired statement records the source.
