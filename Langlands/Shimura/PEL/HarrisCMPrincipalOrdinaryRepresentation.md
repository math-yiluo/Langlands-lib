# Ordinary representation at a large principal Harris level

The fixed-level comparison takes the ordinary polarized fine moduli
scheme and the finite representation of its compatible marked Harris
actions. An actual map over the CM field to the latter is a map to
ordinary moduli together with an actual relative map over it. The
relative functor of points identifies that second map with the compatible
marked order action.

On a connected admissible test, the principal marked class comparison
then identifies the maps with the original compatible families of
normalized ordinary classes. Actual component schemes form a
coproduct. Their restrictions give the same classification on an
arbitrary componentwise admissible test, including the empty scheme.
Pullback factors through the actual map of each source component to its
image component. This gives the natural comparison
`principalOrdinaryMarkedActionRepresents` on the full test category.

The composite of the finite action map with the immersion of ordinary
moduli into projective space is quasi-finite, quasi-compact and
separated. Pulling back the ample `𝒪(1)` therefore gives an ample
line bundle on the finite action scheme. The resulting immersion and
the natural point comparison give
`principalOrdinaryQuasiProjectiveRepresentation`.

`exists_eventualDivisionCMPrincipalOrdinaryRepresentability` constructs
the fixed-level inputs from the ordinary fine moduli proposition and
the finite marked action construction. The uniform positive polarization
degree is obtained from the normalized Harris data. A single positive
modulus bounds both the ordinary representability threshold and the
full-level rigidity threshold. Every multiple meets both bounds.

`divisionCMRepresentabilityStatement_of_largeLevelOrdinary` uses the
principal normal refinement and the normal-quotient premise to descend
to arbitrary small levels. The Artinian lifting and discrete valuation
extension premises then give smoothness and properness. The published
division criterion combines properness with quasi-projectivity to obtain
the projective representation in the division-case statement.

## Dependencies

- `principalOrdinaryMarkedFamilyEquiv` and its pullback equality in
  `Langlands.Shimura.PEL.HarrisCMPrincipalMarkedClass` classify the
  compatible families on connected tests.
- `ordinaryMarkedActionRepresentation` in
  `Langlands.Shimura.PEL.HarrisCMOrdinaryGlobalAction` gives the finite
  marked action scheme over ordinary moduli.
- `harrisIntegralCMComponentHomEquiv` and
  `harrisIntegralCMComponentTestInclusion` in
  `Langlands.Shimura.PEL.HarrisIntegralCMLevelOrbitCoverDisconnectedTests`
  glue maps from the actual connected components, and
  `componentHomTo_ι` in
  `Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes`
  compares a map with its restriction to components.
- `projectiveSpaceTwistOneAmple`, `quasiFiniteAmplePullback` and
  `ampleHQuasiProjective` (modules
  `Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOneAmpleProof`,
  `Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackProof`,
  `Langlands.AlgebraicGeometry.Picard.AmpleHQuasiProjectiveProof`) give
  the projective immersion.
- `exists_eventualOrdinaryCMFieldModuliRepresentation` in
  `Langlands.Shimura.PEL.HarrisTaylorCMOrdinaryAmbient` and
  `exists_harrisPrimitiveOrdinaryDegreeUniform` in
  `Langlands.Shimura.PEL.HarrisPrimitiveOrdinaryDegree` give the
  ordinary moduli schemes and the uniform degree.
- `divisionCMNormalSublevelRepresentabilityStatement_of_principalOrdinary`
  in `Langlands.Shimura.PEL.HarrisTaylorCMPrincipalNormalSublevel` and
  `divisionCMRepresentabilityStatement_of_normalSublevel` in
  `Langlands.Shimura.PEL.HarrisTaylorCMDivisionQuasiProjectiveDecomposition`
  give the descent and the final division criterion.

The theorems `exists_eventualDivisionCMPrincipalOrdinaryRepresentability`
and `divisionCMRepresentabilityStatement_of_largeLevelOrdinary` take the
ordinary fine moduli statement `LargeLevelRepresentabilityStatement` as a
hypothesis, and the latter also takes the normal-quotient, Artinian
lifting and discrete valuation extension statements as hypotheses. This
file does not prove those statements.

Harris–Taylor, *The geometry and cohomology of some simple Shimura
varieties*, §III.1, printed pp. 90–91, formulates the characteristic-zero
moduli problem with a rational action of the algebra on the abelian
scheme up to isogeny, a polarization and a monodromy-invariant adelic
level orbit. Kottwitz, *Points on some Shimura varieties over finite
fields*, J. Amer. Math. Soc. 5 (1992), §5, defines PEL moduli problems
and states their representability for small levels. The presheaf
represented here is the Library's ordinary presheaf of integral
Tate-normalized representatives, which the published
`tateNormalizedCMOrdinaryFamilyEquiv` identifies with the normalized
rational-isogeny families. The construction through ordinary full-level
moduli and a finite action scheme is derived.
