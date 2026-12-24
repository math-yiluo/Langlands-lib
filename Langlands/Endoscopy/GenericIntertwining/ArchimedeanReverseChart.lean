import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReverseDilation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactorDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientJacobian

/-! # Exponential Haar measure on the inversion subgroup and the Weyl quotient -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure
open scoped _root_.Topology ContDiff

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

@[simp] theorem reverseExpHomeomorph_zero : w.reverseExpHomeomorph 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [w.coe_reverseExpHomeomorph, map_zero, Q.nilradicalExpHomeomorph_zero]
  rfl

theorem contDiff_reverse_mul :
    ContDiff ℝ ∞ (fun z : w.reverseSpace × w.reverseSpace =>
      w.reverseExpHomeomorph.symm (w.reverseExpHomeomorph z.1 * w.reverseExpHomeomorph z.2)) := by
  let f (z : w.reverseSpace × w.reverseSpace) :=
    w.reverseExpHomeomorph.symm (w.reverseExpHomeomorph z.1 * w.reverseExpHomeomorph z.2)
  let g (z : w.reverseSpace × w.reverseSpace) :=
    Q.nilradicalExpHomeomorph (w.reverseInclusion z.1) *
      Q.nilradicalExpHomeomorph (w.reverseInclusion z.2)
  have hg : ContDiff ℝ ∞ (fun z => (R.toUnits (g z : G) : 𝔸)) := by
    simp only [g, Subgroup.coe_mul, map_mul, Units.val_mul]
    have h := Q.contDiff_toUnits_nilradicalExpHomeomorph.comp w.reverseInclusion.contDiff
    exact (h.comp contDiff_fst).mul (h.comp contDiff_snd)
  have hi : Function.Injective w.reverseInclusion := fun X Y h =>
    Subtype.ext (congrArg (fun x : Q.nilradical => (x : 𝔸)) h)
  obtain ⟨p, hp⟩ := w.reverseInclusion.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have he : f = p.toContinuousLinearMap ∘ (fun z => Q.nilradicalExpHomeomorph.symm (g z)) := by
    funext z
    have he' : Q.nilradicalExpHomeomorph (w.reverseInclusion (f z)) = g z := by
      apply Subtype.ext
      rw [← w.coe_reverseExpHomeomorph, show w.reverseExpHomeomorph (f z) =
        w.reverseExpHomeomorph z.1 * w.reverseExpHomeomorph z.2 from
          w.reverseExpHomeomorph.apply_symm_apply _]
      rfl
    rw [Function.comp_apply, ← he', Homeomorph.symm_apply_apply]
    exact (LinearMap.congr_fun hp (f z)).symm
  change ContDiff ℝ ∞ f
  rw [he]
  exact p.toContinuousLinearMap.contDiff.comp (Q.contDiff_nilradicalLog_comp hg)

theorem reverse_mul_ad (H : Q.splitPart) (X Y : w.reverseSpace) :
    w.reverseExpHomeomorph.symm (w.reverseExpHomeomorph (w.reverseSplitAd H X) *
      w.reverseExpHomeomorph (w.reverseSplitAd H Y)) = w.reverseSplitAd H
      (w.reverseExpHomeomorph.symm (w.reverseExpHomeomorph X * w.reverseExpHomeomorph Y)) := by
  apply w.reverseExpHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subgroup.coe_mul, w.reverseExpHomeomorph_ad, Homeomorph.apply_symm_apply]
  group

/-- Contracting coordinates on the complement of the Weyl quotient. -/
def reverseChart : ContractingChart w.reverseSpace w.complement where
  chart := w.reverseExpHomeomorph
  zero := w.reverseExpHomeomorph_zero
  smooth := w.contDiff_reverse_mul.of_le (by simp)
  δ t := w.reverseSplitAd (t • -Q.regularElement)
  tendsto := w.tendsto_reverseSplitAd
  equivariant _ := w.reverse_mul_ad _

/-- Exponential coordinates on the integration domain. -/
def expDomain : w.reverseSpace ≃ₜ w.domain :=
  w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives)

variable [MeasurableSpace w.reverseSpace] [BorelSpace w.reverseSpace]
  (μ : Measure w.reverseSpace) [IsAddHaarMeasure μ]

theorem haar_reverseExpHomeomorph [MeasurableSpace w.complement] [BorelSpace w.complement] :
    IsHaarMeasure (μ.map w.reverseExpHomeomorph) :=
  w.reverseChart.haar μ

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

omit [IsAddHaarMeasure μ] in
theorem map_expDomain [MeasurableSpace w.complement] [BorelSpace w.complement] :
    μ.map w.expDomain = w.quotientHaar w.hasOppositeRepresentatives
      (μ.map w.reverseExpHomeomorph) := by
  rw [quotientHaar, Measure.map_map (w.complementHomeomorph _).measurable
    w.reverseExpHomeomorph.measurable]
  rfl

theorem measureLaw_expDomain : w.MeasureLaw (μ.map w.expDomain) := by
  let : MeasurableSpace w.complement := borel _
  have : BorelSpace w.complement := ⟨rfl⟩
  have := w.haar_reverseExpHomeomorph μ
  rw [w.map_expDomain μ]
  exact w.measureLaw_quotientHaar _ _

theorem map_expDomain_ne_zero : μ.map w.expDomain ≠ 0 :=
  (Measure.map_ne_zero_iff w.expDomain.measurable.aemeasurable).mpr (NeZero.ne μ)

theorem finite_map_expDomain : IsFiniteMeasureOnCompacts (μ.map w.expDomain) :=
  IsFiniteMeasureOnCompacts.map μ w.expDomain

theorem sigmaFinite_map_expDomain : SigmaFinite (μ.map w.expDomain) :=
  w.expDomain.toMeasurableEquiv.sigmaFinite_map

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
