import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionUnits
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientHaar

/-! # Change of variables on the archimedean intertwining quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure
open QuotientIntegration
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

theorem toUnits_mem_reverseUnits_iff (n : radical Q) :
    R.toUnits n ∈ w.reverseUnits ↔ n ∈ w.complement := by
  rw [w.toUnits_mem_reverseUnits, w.mem_complement, P.coverNbar_id,
    and_iff_right (Q.coverN_id.le n.property)]

private def complementToUnits : w.complement →* w.reverseUnits where
  toFun n := ⟨R.toUnits n.val, (w.toUnits_mem_reverseUnits_iff _).mpr n.property⟩
  map_one' := Subtype.ext (map_one R.toUnits)
  map_mul' _ _ := Subtype.ext (map_mul R.toUnits _ _)

private theorem embedding_complementToUnits : Topology.IsEmbedding w.complementToUnits :=
  ((R.isEmbedding.comp Topology.IsEmbedding.subtypeVal).comp
    Topology.IsEmbedding.subtypeVal).codRestrict _ _

private theorem surjective_complementToUnits : Function.Surjective w.complementToUnits := by
  intro u
  obtain ⟨g, hg⟩ := Q.contractUnits_le_range u.property.1
  have hu : R.toUnits g ∈ w.reverseUnits := hg ▸ u.property
  let n : radical Q := ⟨g, Q.coverN_id.ge ((w.toUnits_mem_reverseUnits g).mp hu).1⟩
  exact ⟨⟨n, (w.toUnits_mem_reverseUnits_iff n).mp hu⟩, Subtype.ext hg⟩

/-- The opposite complement in the units of the linear realization. -/
def complementUnitsEquiv : w.complement ≃ₜ* w.reverseUnits :=
  { w.embedding_complementToUnits.toHomeomorphOfSurjective w.surjective_complementToUnits with
    map_mul' := w.complementToUnits.map_mul }

theorem complementUnitsEquiv_apply (n : w.complement) :
    (w.complementUnitsEquiv n : 𝔸ˣ) = R.toUnits n.val := rfl

/-- Use the inverse of the opposite representative, expressed in the linear group. -/
def inversionChart : w.domain ≃ₜ w.reverseUnits :=
  (w.invertedSection w.hasOppositeRepresentatives).trans w.complementUnitsEquiv.toHomeomorph

theorem inversionChart_mul (a b : radical Q) (ha : w.rep⁻¹ * (a : G) * w.rep ∈ radical P)
    (hb : w.rep⁻¹ * (b : G) * w.rep ∈ P.coverNbar (MonoidHom.id G)) :
    (w.inversionChart (Quotient.mk _ (a * b)) : 𝔸ˣ) = (R.toUnits b)⁻¹ := by
  let c : w.complement := ⟨b, (w.mem_complement b).mpr hb⟩
  have he : Quotient.mk _ (a * b) = w.complementHomeomorph w.hasOppositeRepresentatives c := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change w.rep⁻¹ * ((a : G) * (b : G) * (b : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P
    rwa [inv_inv, mul_inv_cancel_right]
  rw [he]
  change (w.complementUnitsEquiv (w.invertedSection _ _) : 𝔸ˣ) = _
  rw [w.invertedSection_apply, Homeomorph.symm_apply_apply, map_inv, Subgroup.coe_inv,
    w.complementUnitsEquiv_apply]

private theorem conj_radical {n : G} (z : Q.leviSubgroup) (hn : n ∈ radical Q) :
    (z : G) * n * (z : G)⁻¹ ∈ radical Q :=
  Q.coverN_id.ge (Q.conj_mem_nilradicalSubgroup z.property (Q.coverN_id.le hn))

private theorem moved_conj (z : Q.leviSubgroup) (n : G) :
    w.rep⁻¹ * ((z : G) * n * (z : G)⁻¹) * w.rep =
      (w.rep⁻¹ * (z : G) * w.rep) * (w.rep⁻¹ * n * w.rep) *
        (w.rep⁻¹ * (z : G) * w.rep)⁻¹ := by group

/-- The conjugation action on the left quotient in opposite coordinates. -/
def quotientConj (z : Q.leviSubgroup) : w.domain ≃ₜ w.domain :=
  (w.inversionChart.trans (w.reverseConj z).toHomeomorph).trans w.inversionChart.symm

theorem inversionChart_quotientConj (z : Q.leviSubgroup) (x : w.domain) :
    w.inversionChart (w.quotientConj z x) = w.reverseConj z (w.inversionChart x) :=
  w.inversionChart.apply_symm_apply _

theorem quotientConj_mk (z : Q.leviSubgroup) (n : radical Q) :
    ∃ v : radical Q, (v : G) = (z : G) * (n : G) * (z : G)⁻¹ ∧
      w.quotientConj z (Quotient.mk _ n) = Quotient.mk _ v := by
  obtain ⟨a, b, ha, hb, rfl⟩ := w.exists_radical_factors n
  let a' : radical Q := ⟨_, conj_radical z a.property⟩
  let b' : radical Q := ⟨_, conj_radical z b.property⟩
  have ha' : w.rep⁻¹ * (a' : G) * w.rep ∈ radical P := by
    rw [show (a' : G) = (z : G) * (a : G) * (z : G)⁻¹ from rfl, w.moved_conj]
    exact conj_radical ⟨_, w.conj_mem_sourceLevi z⟩ ha
  have hb' : w.rep⁻¹ * (b' : G) * w.rep ∈ P.coverNbar (MonoidHom.id G) := by
    rw [show (b' : G) = (z : G) * (b : G) * (z : G)⁻¹ from rfl, w.moved_conj, P.coverNbar_id]
    exact P.oppositePair.conj_mem_nilradicalSubgroup (w.conj_mem_sourceLevi z)
      (P.coverNbar_id.le hb)
  refine ⟨a' * b', ?_, w.inversionChart.injective ?_⟩
  · change (z : G) * (a : G) * (z : G)⁻¹ * ((z : G) * (b : G) * (z : G)⁻¹) =
      (z : G) * ((a : G) * (b : G)) * (z : G)⁻¹
    group
  · apply Subtype.ext
    rw [w.inversionChart_quotientConj, w.reverseConj_apply, w.inversionChart_mul a b ha hb,
      w.inversionChart_mul a' b' ha' hb',
      show (b' : G) = (z : G) * (b : G) * (z : G)⁻¹ from rfl, map_mul, map_mul, map_inv]
    group

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}
  [IsFiniteMeasureOnCompacts μ]

theorem haar_inversionChart [MeasurableSpace w.reverseUnits] [BorelSpace w.reverseUnits]
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ) (hμ : μ ≠ 0) :
    IsHaarMeasure (μ.map w.inversionChart) := by
  let : MeasurableSpace w.complement := borel w.complement
  have : BorelSpace w.complement := ⟨rfl⟩
  let e := w.invertedSection w.hasOppositeRepresentatives
  have : IsHaarMeasure (μ.map e) := w.haar_invertedSection w.hasOppositeRepresentatives h hμ
  change IsHaarMeasure (μ.map (w.complementUnitsEquiv ∘ e))
  have hc : Measurable w.complementUnitsEquiv := w.complementUnitsEquiv.continuous.measurable
  rw [← Measure.map_map hc e.measurable]
  exact w.complementUnitsEquiv.isHaarMeasure_map _

private theorem map_of_char {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [MeasurableSpace C] [BorelSpace C] [LocallyCompactSpace C] (ν : Measure C)
    [IsHaarMeasure ν] [ν.Regular] (α : C ≃ₜ* C) {r : ℝ}
    (hα : (mulEquivHaarChar α : ℝ) = Real.exp r) :
    ν.map α = ENNReal.ofReal (Real.exp (-r)) • ν := by
  rw [Real.exp_neg, ← hα, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul]
  conv_rhs => rw [← mulEquivHaarChar_smul_map ν α]
  rw [smul_smul, inv_mul_cancel₀ (mulEquivHaarChar_pos α).ne', one_smul]

theorem map_quotientConj
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ)
    (m : Q.zeroLeviSubgroup) (X : Q.splitPart) :
    μ.map (w.quotientConj (⟨m, m.property.1⟩ * Q.splitPartExp X)) =
      ENNReal.ofReal (Real.exp (P.rho (w.split X) - Q.rho X)) • μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let : MeasurableSpace w.reverseUnits := borel w.reverseUnits
  have : BorelSpace w.reverseUnits := ⟨rfl⟩
  let : LocallyCompactSpace w.reverseUnits := w.isExpLieAlgebra_reverseUnits.locallyCompactSpace
  have := w.secondCountable_complement
  have : SecondCountableTopology w.reverseUnits :=
    w.complementUnitsEquiv.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have := w.haar_inversionChart h hμ
  let z : Q.leviSubgroup := ⟨m, m.property.1⟩ * Q.splitPartExp X
  have hc : Measurable (w.reverseConj z) := (w.reverseConj z).continuous.measurable
  have hα : (mulEquivHaarChar (w.reverseConj z) : ℝ) =
      Real.exp (Q.rho X - P.rho (w.split X)) := w.haarChar_reverseConj m X
  have he : w.inversionChart ∘ w.quotientConj z = w.reverseConj z ∘ w.inversionChart :=
    funext (w.inversionChart_quotientConj z)
  apply w.inversionChart.measurableEmbedding.map_injective
  rw [Measure.map_map w.inversionChart.measurable (w.quotientConj z).measurable,
    he, ← Measure.map_map hc w.inversionChart.measurable,
    Measure.map_smul _ w.inversionChart.measurable.aemeasurable,
    map_of_char _ _ hα, neg_sub]

/-- Right invariance implies the full change of variables law for the intertwining integral. -/
theorem measureLaw_of_right
    (h : ∀ n : radical Q, MeasurePreserving (rightTranslate w.intersection n) μ μ) :
    w.MeasureLaw μ := by
  refine ⟨h, fun m X => ?_⟩
  let z : Q.leviSubgroup := ⟨m, m.property.1⟩ * Q.splitPartExp X
  refine ⟨w.quotientConj z, (w.quotientConj z).measurable, ?_, w.map_quotientConj h m X⟩
  rw [Q.coverA_id]
  exact w.quotientConj_mk z

theorem measureLaw_quotientHaar (hw : w.HasOppositeRepresentatives)
    [MeasurableSpace w.complement] [BorelSpace w.complement]
    (ν : Measure w.complement) [IsHaarMeasure ν] :
    w.MeasureLaw (w.quotientHaar hw ν) := by
  have := w.finite_quotientHaar hw ν
  exact w.measureLaw_of_right (w.quotientHaar_right hw ν)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
