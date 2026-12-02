import Langlands.Representation.Conductor.PadicEssentialStatement
import Langlands.Representation.Conductor.EssentialConductorFieldReduction
import Langlands.Representation.Conductor.PadicSphericalLFactorGenerationProof
import Langlands.Representation.Conductor.EssentialDualComparisonProof
import Langlands.Representation.Conductor.ConductorMinimalityProof
import Langlands.Representation.Conductor.TrivialCharacterEpsilonProof
import Langlands.Representation.Whittaker.MirabolicRestrictionInjectivityProof

/-!
# The essential-vector and conductor theorems over p-adic fields

`PadicEssentialConductorStatement`: Jacquet 2012, Theorem 1 with its uniqueness clause,
and JPSS 1981, Theorem (5.1), over the field `K.Carrier` of a p-adic field `K` with its
canonical structures. Essential vectors exist over `K.Carrier` by
`essentialVectorExistenceAt_of_generationAt` from the spherical L-factor generation facts
`padicSphericalLFactorGeneration`; the per-field reductions of
`Langlands.Representation.Conductor.EssentialConductorFieldReduction` then give the three
propositions, with the all-field theorems `mirabolicRestrictionInjectivity`,
`essentialDualComparison`, `conductorMinimalityStatement` and `trivialCharacterEpsilon`.

The same inputs show that the general `EssentialConductorStatement` follows from the
general `SphericalLFactorGenerationStatement`
(`essentialConductorStatement_of_sphericalLFactorGeneration`).
-/

noncomputable section

namespace Langlands.Conductor

open Langlands.Whittaker

universe uF uV

/-- Essential vectors exist over the field of every p-adic field: Jacquet 2012, Theorem 1,
existence part, from the spherical L-factor generation facts over p-adic fields. -/
theorem padicEssentialVectorExistence (p : ℕ) [Fact p.Prime] (K : PadicField.{uF} p) :
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.valuativeRel
    letI := K.canonicalTopologicalData.localField
    EssentialVectorExistenceAt.{uF, uV} K.Carrier := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  exact essentialVectorExistenceAt_of_generationAt K.Carrier
    (padicSphericalLFactorGeneration.{uF, uV} p K)

/-- Jacquet 2012, Theorem 1 with its uniqueness clause, over p-adic fields. -/
theorem padicEssentialVector : PadicEssentialVectorStatement.{uF, uV} := by
  intro p _ K
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  exact essentialVectorAt_of_existenceAt K.Carrier (padicEssentialVectorExistence p K)
    mirabolicRestrictionInjectivity

/-- JPSS 1981, Theorem (5.1)(i)-(iii), over p-adic fields. -/
theorem padicConductorExponent : PadicConductorExponentStatement.{uF, uV} := by
  intro p _ K
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  exact @conductorExponentAt_of_existenceAt K.Carrier _ _ _ _
    (padicEssentialVectorExistence p K)
    mirabolicRestrictionInjectivity essentialDualComparison conductorMinimalityStatement
    trivialCharacterEpsilon

/-- JPSS 1981, Theorem (5.1)(ii), first clause, over p-adic fields: every essential
vector is fixed at the level of the epsilon factor. -/
theorem padicEssentialVectorLevel : PadicEssentialVectorLevelStatement.{uF, uV} := by
  intro p _ K
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  exact @essentialVectorLevelAt_of_existenceAt K.Carrier _ _ _ _
    (padicEssentialVectorExistence p K)
    mirabolicRestrictionInjectivity essentialDualComparison

/-- **The corrected essential-vector and conductor theorems over p-adic fields**: Jacquet
2012, Theorem 1 with its uniqueness clause, and JPSS 1981, Theorem (5.1). -/
theorem padicEssentialConductor : PadicEssentialConductorStatement.{uF, uV} :=
  ⟨padicEssentialVector, padicConductorExponent, padicEssentialVectorLevel⟩

/-- Over every nonarchimedean local field, the general `EssentialConductorStatement`
follows from the general spherical L-factor generation facts alone: the other inputs of
`essentialConductorStatement_of` are proved over every such field. -/
theorem essentialConductorStatement_of_sphericalLFactorGeneration
    (hgen : SphericalLFactorGenerationStatement.{uF, uV}) :
    EssentialConductorStatement.{uF, uV} :=
  essentialConductorStatement_of
    (fun F _ _ _ _ => essentialVectorExistenceAt_of_generationAt F (hgen F))
    mirabolicRestrictionInjectivity essentialDualComparison conductorMinimalityStatement
    trivialCharacterEpsilon

end Langlands.Conductor
