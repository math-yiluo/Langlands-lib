# Genuine Cartan characters and elliptic factorization

`Frame.EllipticParameter` tests a genuine character of the $Q$-cover against
an orthogonal L-section $\phi$. It requires a compact torus cocycle and an
elliptic lift through which $\phi$ factors up to dual conjugation. The ordinary
character of that same cocycle pulls back along the compact Cartan frame.
After change of positive system and passage to the cover it must equal a real
Weyl translate of the given genuine character. Dual conjugation takes place
in the factorization, while real Weyl transport takes place on the cover.

`EllipticParameter.cocycle` passes to the standard representation by
`Factors.class_eq`. For the converse, assume $\phi$ is admissible, stable
under the outer action and has finite dual centralizer. An elliptic lift
exists by `exists_ellipticLift`, and `factors_iff_class_of_stable` from
`ProductRealTorusFactor` supplies the dual conjugacy for the cocycle in the
matrix criterion. `EllipticParameter.uniform` uses the original factorization
to realize the standard image and then applies the same criterion to every
elliptic lift. Both the cocycle and the real Weyl element remain fixed.

For a discrete sum whose orthogonal angular factor realizes the standard
image, `ellipticParameter_iff_spectral` combines this comparison with
`cocycleParameter_iff_spectral` from `ProductRealTorusParameter`. The result
is the differential and central character criterion under the stable discrete
hypotheses. The forward implication to `SpectralFamily`, proved separately by
`EllipticParameter.occurs`, needs only the given factorization, the standard
image and discrete angular hypotheses, independent frame forms, and the
specified discrete series and regular character data with `StrongFormula`
for a nonzero scalar. This calculation does not derive the character formula
or identify an entire packet.
