# A single detecting profile on the norm-one quotient

For a fixed ordered cuspidal datum, `datumPacketOnQuotient` evaluates its
pseudo-Eisenstein packet on the matrix of the chosen representative of a
norm-one rational coset. `datumProfilePairing` integrates the complex inner
product of the canonical norm-one pullback of a vector with this function.
The inner product is linear in its second argument.

For data trivial on the positive split centres and a smooth compactly supported
profile, `memLp_datumPacketOnQuotient` deduces square integrability from
`generalLinearCuspidalDatumPacketUnfolding`. The continuous rational function
and canonical class in that theorem represent the packet almost everywhere
after pullback, by `normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass`.
The lemma `datumProfilePairing_eq_inner` identifies the integral with the
Hilbert space inner product for any such representative.

`exists_datumProfilePairing_of_higherPacketDetection` applies this comparison
to the closed span in `cuspidalDatumPacketSpace` when the detecting datum has
at least three blocks. If every algebraic vector paired to zero with every
generator, orthogonality to each vector would extend to the closed span.
Continuity and density of the image of the algebraic realization would then
force the pairing with the entire summand to vanish. Thus there are one
algebraic vector, one section and one smooth compactly supported profile
with nonzero pairing. The isometry `canonicalNormOnePullback` preserves this
value. These choices precede any choice of finite place.
