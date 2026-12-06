# Gluing affine-local resolutions

`SmoothLocusResolution.ofAffineOpens` constructs a smooth-locus resolution from
reduced models over the affine opens of a scheme. For each inclusion of affine
opens it assumes that there is a transition map making the smaller model a
pullback of the larger one.

An inclusion of affine opens pulls back the smooth locus of the larger open to
that of the smaller open. Two transition maps over that inclusion therefore
agree on the inverse image of the smaller smooth locus, by the isomorphism
property of the larger model. This inverse image is dense in the reduced source.
Properness makes the larger model separated over its affine base, so the two
maps agree everywhere.

The proof uses this uniqueness to verify the identity and composition laws for
a choice of cartesian transition maps. The resulting diagram gives relative
gluing data for the locally directed cover by affine opens. Applying
`SmoothLocusResolution.glue` yields the smooth-locus resolution of the base
scheme.
