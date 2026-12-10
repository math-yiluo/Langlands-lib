# Representability of the division-case normalized Harris CM presheaf

`divisionCMRepresentability` proves `DivisionCMRepresentabilityStatement`.
For division data, at every sufficiently small transporter level the
normalized CM presheaf is naturally represented by a componentwise
admissible scheme over `Spec F` that is smooth over `F` and admits a
closed immersion into finite projective space over `F`. The comparison
uses `uliftYoneda` on the full componentwise admissible test category.

The ordinary fine moduli statement is supplied by `largeLevelRepresentability` of
`Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityProof`,
and normal-quotient descent by `cmQuasiProjectiveNormalQuotient` of
`Langlands.Shimura.PEL.HarrisTaylorCMNormalQuotientDescentProof`.
The Artinian lifting and valuative existence inputs are
`divisionCMArtinianLifting` of `HarrisTaylorCMDivisionArtinianLiftingProof`
and `divisionCMDiscreteValuativeExistence` of
`HarrisTaylorCMDivisionValuativeExistenceProof`, respectively. The ordinary
moduli bundle takes the named tensor and Picard premises, group
compatibility of the dual base-change comparison from `dualAbelianBaseChange`,
and the given polarization base-change hypothesis.

`divisionCMRepresentabilityStatement_of_largeLevelOrdinary` supplies the
principal-level models from ordinary full-level moduli with the finite
scheme of compatible marked actions. Normal refinement and descent give
quasi-projective representations at the original small levels. The two
extension criteria give smoothness and properness, and proper
quasi-projectivity gives projectivity.

This assembly uses the characteristic-zero normalized classes and the
componentwise test prescription of Harris–Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties*, III.1, printed pp. 89–91.
The passage from ordinary polarized moduli to the determinant-condition
problem and the combination of smooth quasi-projective representability
with division-case properness correspond to Kottwitz, *Points on some
Shimura varieties over finite fields*, §5, printed pp. 390–392.
