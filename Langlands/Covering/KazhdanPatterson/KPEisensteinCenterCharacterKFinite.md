# Infinitesimal character on compact-finite Kazhdan–Patterson sections

`KPEisensteinCenterCharacterKFiniteStatement` concerns arbitrary admissible Kazhdan–Patterson
cocycle data and a continuation `Eis ν f` of the Eisenstein series on the scalar holomorphy
domain `U`. For each `z` in `ArchimedeanGL.EnvelopingCenter K r`, there is an entire function
`χ : ℂʳ → ℂ` such that `z · Eis ν f = χ(ν) Eis ν f` for every `ν ∈ U` and every inducing
section `f` finite under the archimedean compact subgroup. Here `f` is in `kpEisensteinSections`,
and `IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f` says its
right translates by the preimage of the standard archimedean compact subgroup span a
finite-dimensional space. The hypotheses on `Eis` are agreement with the flat-family sum
in the shifted dominant chamber and scalar meromorphy with domain of holomorphy `U`, as in
`KPEisensteinCenterCharacterStatement`.

The shifted convergence chamber in `IsKPEisensteinDominant` is the one in Kazhdan–Patterson,
*Metaplectic forms*, §II.1, pp. 107–109, with consecutive differences of `λ + Re ν` greater
than `1`. The compact-finiteness condition is the one used for Fréchet continuation in
`KPCoverFrechetContinuationKFiniteStatement`.

`kpEisensteinCenterCharacterKFinite_of_centerCharacter` derives the restriction from
`KPEisensteinCenterCharacterStatement` by reusing its entire scalar `χ` and applying its
center-action identity to the given inducing section.
