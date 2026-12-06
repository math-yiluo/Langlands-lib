import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleOrbits
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! Integrability of the ordinary and twisted semisimple orbital integrands at a split chart. -/

noncomputable section

open NumberField MeasureTheory Topology

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace baseField_properSpace

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private theorem continuous_complexHeckeFunction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Subgroup G} (hJ : IsOpen (J : Set G))
    (f : LevelHecke.LevelHeckeAlgebra ℚ J) : Continuous (complexHeckeFunction f) := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  exact (continuous_of_discreteTopology : Continuous fun q : G ⧸ J => (f.1 q : ℂ)).comp
    QuotientGroup.continuous_mk

private theorem hasCompactSupport_complexHeckeFunction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {J : Subgroup G} (hJ : IsCompact (J : Set G))
    (f : LevelHecke.LevelHeckeAlgebra ℚ J) : HasCompactSupport (complexHeckeFunction f) := by
  classical
  refine hasCompactSupport_of_finite_translates hJ (f.1.support.image Quotient.out)
    (complexHeckeFunction f) fun g hg => ?_
  let q : G ⧸ J := QuotientGroup.mk g
  have hq : q ∈ f.1.support := Finsupp.mem_support_iff.mpr fun h => hg (by
    change (f.1 q : ℂ) = 0
    rw [h, Rat.cast_zero])
  exact ⟨q.out, Finset.mem_image_of_mem _ hq, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩

/-- The two semisimple orbital integrands at the split charts are integrable
for every compatible quotient measure in the statement. -/
theorem splitChartSemisimpleIntegrability : SplitChartSemisimpleIntegrabilityStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B _ _ gamma hss
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  constructor
  · intro x hx mF _ _ _ mx _ _ nx hnx
    have := baseField_locallyCompactSpace p
    have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
    have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
    have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
    have := hnx.regular
    have he := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id _) continuous_id x
      (isClosed_range_splitChart_conj hsplit D.geometric hss hx)
    exact integrable_twistedOrbitFunction_of_isClosedEmbedding (MonoidHom.id _) x he nx
      (complexHeckeFunction B.fj) (continuous_complexHeckeFunction D.baseOpen _)
      (hasCompactSupport_complexHeckeFunction D.baseCompact _)
  · intro δ hδ mU _ _ _ md _ _ nd hnd
    have := extension_isTopologicalRing D
    have := D.extension.localData.fieldT2
    have : LocallyCompactSpace D.extension.field.Carrier :=
      D.extension.localData.localField.toLocallyCompactSpace
    have := D.extension.localData.moduleTopology
    have : SecondCountableTopology D.extension.field.Carrier :=
      secondCountable_of_isModuleTopology ℚ_[p] D.extension.field.Carrier
    have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
    have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution D.extension.field.Carrier
    have := points_secondCountableTopology σ.rationalInvolution D.extension.field.Carrier
    have := hnd.regular
    have he := isClosedEmbedding_twistedOrbitFunction_id D.twist (continuous_twist D) δ
      (isClosed_range_splitChart_twistedConj hsplit D hss hδ)
    exact integrable_twistedOrbitFunction_of_isClosedEmbedding D.twist δ he nd
      (complexHeckeFunction D.phi) (continuous_complexHeckeFunction D.extensionOpen _)
      (hasCompactSupport_complexHeckeFunction D.extensionCompact _)

end Langlands.Shimura.KottwitzLocal
