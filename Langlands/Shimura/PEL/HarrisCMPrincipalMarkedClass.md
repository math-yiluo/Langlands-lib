# Classification of principal normalized classes

Fix a connected admissible test with a geometric point and a Harris
level whose Hodge transport equals the principal congruence subgroup
at the marking modulus. Supply the ordinary fine moduli scheme and
its universal datum with the uniform polarization degree.
`PrincipalOrdinaryMarkedData` chooses an actual map to that scheme
over the CM field and a compatible integral order action on the
pulled-back datum.

`principalOrdinaryMarkedClassEquiv` sends this data to the original
ordinary class of the reconstructed normalized representative. Equality
of two such classes gives an equivariant isomorphism of the two marked
ordinary pullbacks. The ordinary fine moduli comparison gives equality
of the classifying maps. The modulus is required to exceed the
ordinary cubic full-level rigidity bound. Rigidity then makes the
isomorphism the identity on that pullback and forces equality of the
order actions.

For surjectivity, first quadruple the primitive polarization of a
representative within its original class. Its marked ordinary datum
classifies a map to the ordinary scheme. Conjugating the actual order
action along a polarized marked isomorphism gives a compatible order
action on the pullback. The comparison for the reconstructed
representative identifies its class with the one initially given.

Changing the geometric point preserves the ordinary polarization,
ordered marking, and actual order action. Base change uses the marked
isomorphisms for the normalized pullback and the successive ordinary
pullback. The relative endomorphism restriction intertwines the same
actual maps. These comparisons give `principalOrdinaryMarkedFamilyEquiv`
on compatible families over connected tests and its pullback equality.

## Dependencies

- `principalRepresentativeOfOrdinaryAction` and its comparison
  `principalRepresentativeOfOrdinaryAction_datumIso` in
  `Langlands.Shimura.PEL.HarrisCMPrincipalActionRepresentative` reconstruct
  the normalized representative from an ordinary map and its action.
- `principalTransportedOrderAction` in
  `Langlands.Shimura.PEL.HarrisCMPrincipalActionTransport` conjugates the
  order action along a polarized marked isomorphism.
- `tateNormalizedCMQuadrupledRepresentative` in
  `Langlands.Shimura.PEL.HarrisTaylorCMQuadrupledRepresentative`
  quadruples the polarization inside the original ordinary class, with
  the uniform degree.
- `tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff` in
  `Langlands.Shimura.PEL.HarrisTaylorCMPrincipalFiniteDatum` compares
  normalized representatives through their principal finite data.
- `PolarizedIso.eq_refl_of_cubicFieldEmbedding` in
  `Langlands.AbelianScheme.PolarizedFiniteLevel.GeometricPointRigidity`
  is the full-level rigidity used for injectivity, with the bound
  `(cubicProjectiveDimension g d + 1) * (6 ^ g * d * g!) < m`.
- `relativeEndRestrict_comparison_intertwines` in
  `Langlands.AbelianScheme.RelativeIntegralActionComparison` gives the
  equivariance of the successive pullback comparison.

The ordinary fine moduli scheme enters as the supplied
`OrdinaryCMFieldModuliRepresentation`; this module does not construct it.
Harris–Taylor, *The geometry and cohomology of some simple Shimura
varieties*, §III.1, printed pp. 90–91, formulates the characteristic-zero
moduli problem with a rational action of the algebra on the abelian
scheme up to isogeny, a polarization and a monodromy-invariant adelic
level orbit. The integral order action used here belongs to the
Library's derived presentation by ordinary classes of integral
Tate-normalized representatives. This module derives the marked-action
classification of those classes at principal level. The published
`tateNormalizedCMOrdinaryFamilyEquiv` in
`Langlands.Shimura.PEL.HarrisTaylorCMOrdinaryPresheaf` identifies these
ordinary families with the normalized rational-isogeny families.
