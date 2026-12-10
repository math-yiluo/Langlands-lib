# Spherical majorants in a simple-root convergence chamber

`iwasawaWeight_glCoordinateEmbedding` computes the spherical weight of an
adelic matrix inserted along increasing coordinates. Insertion sends the
upper triangular and standard compact factors to the corresponding subgroups
and puts a unit diagonal on every complementary coordinate. The weight is
therefore the weight of the inserted block with the restricted exponent.

For an adjacent reflection the inversion set consists of one pair. Its
upper unipotent matrix is a single transvection, and the permutation matrix
and transvection both come from the corresponding two-coordinate block.
`integrable_iwasawaWeight_simpleReflection` reindexes the product of
covolume-one additive Haar measures by the equivalence of singleton
inversion sets. It applies the rank-two case of
`integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight` to the
restriction of the full exponent `l + ρ`, with the rank-two `ρ` subtracted
to obtain the rank-two inducing exponent. Since each `ρ` has adjacent
difference one, the rank-two convergence condition is `1 < l k - l k'`.
`exists_iwasawaWeight_mul_le_of_isCompact` gives the bound after a fixed
right translation.

`integrable_iwasawaWeight_simpleReflection_comp` uses the projection of
the rational permutation lift and the unipotent lift to apply this bound
on the cover.
