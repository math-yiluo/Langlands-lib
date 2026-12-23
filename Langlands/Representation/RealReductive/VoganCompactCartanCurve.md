# Compact Cartan curves in a second matrix realization

`VoganCartan.CompactMatch` identifies the maximal compact subgroup of $D$
with the compact Cartan subgroup of $R$ by a group isomorphism preserving
their images in the units of the same real algebra. Both directions are
continuous by the defining embeddings of the two groups. This is a criterion
for lifting the curves used in the definition of a Harish-Chandra pair.

`compact_le_of_real` shows that a complex subspace containing all real
compact Cartan vectors contains the intersection of the complex Cartan with
the complexified compact Lie algebra. Apply the compact projection to the
complex span of the real Cartan. On real vectors it kills the split part,
and on the intersection it acts as the identity. In the opposite direction,
`compact_of_tmul` recovers real Cartan membership by taking real parts and
compactness by taking real parts of the Cartan involution identity.

`CompactMatch.lift` takes a curve in the maximal compact of $D$ whose image
is tangent in $R$ with velocity in the complex Cartan. Pair compatibility
puts this velocity in the compact algebra, so its underlying real vector is
in the compact Cartan. All its real exponentials belong to the compact
Cartan subgroup. The unit identity therefore puts the vector in the Lie
algebra of $D$ by `mem_lieAlgebra`. The same derivative witnesses tangency
in $D$. `unique_velocity` follows from uniqueness of derivatives in the
ambient algebra. These facts use the matrix definitions of `IsPairTangent`
and `VoganCartan`.
