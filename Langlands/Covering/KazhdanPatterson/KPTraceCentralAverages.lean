import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Analysis.FiniteSpanIntegral
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.CentralTestNorm
import Langlands.BaseChange.GeneralLinearFiniteAlgebra

/-! # Central averages and the local traces in the Kazhdan–Patterson comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration HarmonicAnalysis
open Classification (HasScalarCharacter)

private theorem average_mul {Z G : Type*} [Group Z] [Group G] [MeasurableSpace Z]
    [MeasurableMul Z] (μZ : Measure Z) [IsMulRightInvariant μZ] (j : Z →* G)
    (ω : Z →* ℂˣ) (f : G → ℂ) (z : Z) (g : G) :
    (∫ w, f (j w * (j z * g)) * (ω w : ℂ) ∂μZ) =
      (ω z : ℂ)⁻¹ * ∫ w, f (j w * g) * (ω w : ℂ) ∂μZ := by
  rw [← integral_mul_right_eq_self (μ := μZ) (fun w => f (j w * g) * (ω w : ℂ)) z,
    ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  rw [map_mul, map_mul, Units.val_mul, mul_assoc (j w), ← mul_assoc _ (ω w : ℂ),
    mul_comm _ (ω z : ℂ), inv_mul_cancel_left₀ (ω z).ne_zero]

theorem centerAverage_mul {G : Type*} [Group G] [MeasurableSpace (Subgroup.center G)]
    [MeasurableMul (Subgroup.center G)] (μZ : Measure (Subgroup.center G))
    [IsMulRightInvariant μZ] (ω : Subgroup.center G →* ℂˣ) (f : G → ℂ)
    (z : Subgroup.center G) (g : G) :
    centerAverage μZ ω f (z.val * g) = (ω z : ℂ)⁻¹ * centerAverage μZ ω f g :=
  average_mul μZ (Subgroup.center G).subtype ω f z g

theorem glCentralAverage_mul {F : Type*} [Field F] [MeasurableSpace Fˣ]
    [MeasurableMul Fˣ] {r : ℕ} (μZ : Measure Fˣ) [IsMulRightInvariant μZ]
    (ω : Fˣ →* ℂˣ) (f : GeneralLinear r F → ℂ) (z : Fˣ) (g : GeneralLinear r F) :
    glCentralAverage μZ ω f (GeneralLinear.scalar z * g) =
      (ω z : ℂ)⁻¹ * glCentralAverage μZ ω f g :=
  average_mul μZ GeneralLinear.scalar ω f z g

section Coefficient

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {ω : Subgroup.center G →* ℂˣ}

/-- The product on the central quotient of an inverse-equivariant test function and
an algebraic matrix coefficient with central character `ω`. -/
def centralCharacterCoefficient (hω : HasScalarCharacter ρ (Subgroup.center G).subtype ω)
    (φ : G → ℂ) (hφ : ∀ (z : Subgroup.center G) g, φ (z.val * g) = (ω z : ℂ)⁻¹ * φ g)
    (v : V) (L : V →ₗ[ℂ] ℂ) : LeftQuotient (Subgroup.center G) → ℂ :=
  descend (Subgroup.center G) (fun g => φ g * L (ρ g v)) (by
    intro z g
    have hz : ρ z.val (ρ g v) = (ω z : ℂ) • ρ g v := hω z _
    rw [hφ, map_mul, Module.End.mul_apply, hz, map_smul, smul_eq_mul,
      mul_comm _ (φ g), mul_assoc, inv_mul_cancel_left₀ (ω z).ne_zero])

variable [MeasurableSpace (Subgroup.center G)] [MeasurableMul (Subgroup.center G)]
    (μZ : Measure (Subgroup.center G)) [IsMulRightInvariant μZ]
    (hω : HasScalarCharacter ρ (Subgroup.center G).subtype ω)

theorem centralCharacterCoefficient_centerAverage (f : G → ℂ) (v : V) (L : V →ₗ[ℂ] ℂ) :
    centralCharacterCoefficient hω (centerAverage μZ ω f) (centerAverage_mul μZ ω f) v L =
      quotientAverage (Subgroup.center G) μZ (fun g => f g * L (ρ g v)) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ g =>
    rw [centralCharacterCoefficient, descend_mk, quotientAverage_mk, centerAverage,
      ← integral_mul_const]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hz : ρ z.val (ρ g v) = (ω z : ℂ) • ρ g v := hω z _
    rw [map_mul, Module.End.mul_apply, hz, map_smul, smul_eq_mul, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (LeftQuotient (Subgroup.center G))]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {ν : Measure (LeftQuotient (Subgroup.center G))}
    (hν : IsCompatible (Subgroup.center G) μ μZ ν)

include hν in
theorem integratedAction_dual_centerAverage (hρ : IsSmooth ρ) (f : SchwartzBruhat G)
    (v : V) (L : V →ₗ[ℂ] ℂ) :
    L (Hecke.integratedAction μ ρ hρ f v) =
      ∫ q, centralCharacterCoefficient hω (centerAverage μZ ω f) (centerAverage_mul μZ ω f)
        v L q ∂ν := by
  rw [Hecke.integratedAction_dual, centralCharacterCoefficient_centerAverage]
  exact (hν.integral_formula _ (f.locallyConstant.comp₂ (Hecke.orbitMap_locallyConstant ρ
    (hρ v)) (fun a w => a * L w)).continuous f.hasCompactSupport.mul_right).symm

include hω hν in
theorem integratedAction_eq_of_centerAverage_eq (hρ : IsSmooth ρ) {f f' : SchwartzBruhat G}
    (he : centerAverage μZ ω f = centerAverage μZ ω f') :
    Hecke.integratedAction μ ρ hρ f = Hecke.integratedAction μ ρ hρ f' := by
  apply LinearMap.ext
  intro v
  apply Analysis.FiniteSpanIntegral.eq_of_dual_eq
  intro L
  rw [integratedAction_dual_centerAverage μZ hω hν, integratedAction_dual_centerAverage μZ hω hν]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | _ g => simp only [centralCharacterCoefficient, descend_mk, he]

include hω hν in
theorem distribution_eq_of_centerAverage_eq [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [IsMulLeftInvariant μ] (hρ : IsAdmissible ρ)
    {f f' : SchwartzBruhat G} (he : centerAverage μZ ω f = centerAverage μZ ω f') :
    Character.distribution μ ρ hρ f = Character.distribution μ ρ hρ f' := by
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  exact integratedAction_eq_of_centerAverage_eq μZ hω hν hρ.1 he

end Coefficient

/-- For a second countable group with two-sided Haar measure, equality of the
averages for the given central character suffices for equality of traces. -/
theorem distribution_eq_of_centerAverage_eq_haar
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (Subgroup.center G)]
    [BorelSpace (Subgroup.center G)] [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μZ : Measure (Subgroup.center G)) [μZ.IsHaarMeasure]
    {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ) {ω : Subgroup.center G →* ℂˣ}
    (hω : HasScalarCharacter ρ (Subgroup.center G).subtype ω)
    {f f' : SchwartzBruhat G} (he : centerAverage μZ ω f = centerAverage μZ ω f') :
    Character.distribution μ ρ hρ f = Character.distribution μ ρ hρ f' := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center G) := hZ.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center G) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  have : μZ.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun s => Subtype.ext (Subgroup.mem_center_iff.mp z.property s.val)
    rw [heq, map_mul_left_eq_self]⟩
  let : MeasurableSpace (LeftQuotient (Subgroup.center G)) := borel _
  have : BorelSpace (LeftQuotient (Subgroup.center G)) := ⟨rfl⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (Subgroup.center G) hZ μ μZ
  exact distribution_eq_of_centerAverage_eq μZ hω hν hρ he

section GeneralLinear

open GeneralLinear

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {r : ℕ}

/-- In positive rank the scalar average is the average for the pushforward
measure on the full center, with the character transported by the same map. -/
theorem centerAverage_scalar [MeasurableSpace (Subgroup.center (GeneralLinear r F))]
    [BorelSpace (Subgroup.center (GeneralLinear r F))]
    (hr : 0 < r) (μZ : Measure Fˣ) (ω : Fˣ →* ℂˣ) (f : GeneralLinear r F → ℂ) :
    centerAverage (μZ.map (scalarCenterContinuousEquiv hr))
        (ω.comp (scalarCenterContinuousEquiv hr).symm.toMonoidHom) f =
      glCentralAverage μZ ω f := by
  let e := scalarCenterContinuousEquiv (R := F) hr
  funext g
  refine (integral_map_equiv e.toHomeomorph.toMeasurableEquiv
    (fun z => f (z.val * g) * (ω (e.symm z) : ℂ))).trans ?_
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change f ((e z).val * g) * (ω (e.symm (e z)) : ℂ) = _
  rw [e.symm_apply_apply]
  rfl

end GeneralLinear

theorem distribution_eq_of_glCentralAverage_eq
    {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {r : ℕ} (hr : 0 < r)
    [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    [TotallyDisconnectedSpace (GeneralLinear r F)] [AddCommGroup V] [Module ℂ V]
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] (μZ : Measure Fˣ) [μZ.IsHaarMeasure]
    {ρ : Representation ℂ (GeneralLinear r F) V} (hρ : IsAdmissible ρ) {ω : Fˣ →* ℂˣ}
    (hω : HasScalarCharacter ρ GeneralLinear.scalar ω)
    {f f' : SchwartzBruhat (GeneralLinear r F)}
    (he : glCentralAverage μZ ω f = glCentralAverage μZ ω f') :
    Character.distribution μ ρ hρ f = Character.distribution μ ρ hρ f' := by
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have := BaseChange.generalLinear_haar_rightInvariant F r μ
  let e := GeneralLinear.scalarCenterContinuousEquiv (R := F) hr
  have := e.isHaarMeasure_map μZ
  apply distribution_eq_of_centerAverage_eq_haar μ (μZ.map e) hρ
    (ω := ω.comp e.symm.toMonoidHom)
  · intro z v
    obtain ⟨a, rfl⟩ := e.surjective z
    change ρ (GeneralLinear.scalar a) v = (ω (e.symm (e a)) : ℂ) • v
    rw [e.symm_apply_apply, hω]
  · exact (centerAverage_scalar hr μZ ω f).trans (he.trans (centerAverage_scalar hr μZ ω f').symm)

end Langlands.KazhdanPatterson
