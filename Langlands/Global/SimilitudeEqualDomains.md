# Reduction to equal finite masses on special unitary groups

`HasFiniteDomainMass Γ μ v` means that $v$ is finite and some fundamental
domain for left translation by $Γ$ has measure $v$. For a discrete subgroup
of a second countable locally compact group with Borel Haar measure, the
chosen Borel domain then has the same mass by `IsFundamentalDomain.measure_eq`.
The argument of `UnitFundamentalDomain` extends to this setting. The preimage
of the chosen domain under right translation is another fundamental domain.
By `Langlands.ModularCharacter.map_mul_right_eq_smul`, the right translation
scales Haar measure by a constant. The domain has nonzero mass because
countably many translates cover almost everywhere. Cancelling its finite
positive mass shows that the constant is one. In the Polish case,
`discreteQuotientMeasure_isCompatible` thus provides a compatible quotient
for counting measure, of total mass $v$.

`unitarySimilitudeInnerTwistCovolume_of_equalDomains` assumes that for each
pair of special unitary basis products associated to the original involution
and its Hermitian twist with a common stable order, there is a common finite
fundamental domain mass. The value may depend on the pair.
Apply `unitarySimilitudeInnerTwistCovolume_of_fullSpecialUnitaryTrace` and
`exists_basisFiniteProduct` to express the two trace measures as such products.
The preceding quotient construction applies to the discrete rational subgroups
with their respective Haar measures. Their common mass supplies the required
equality. This is a conditional reduction and leaves the comparison of the
basis products as its hypothesis.
