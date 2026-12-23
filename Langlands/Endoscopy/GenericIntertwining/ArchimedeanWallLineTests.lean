import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallNormalization

/-! # Compact-finite tests for two continued Weyl integrals on a common line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall
open _root_.MeasureTheory _root_.MeasureTheory.Measure Filter
open scoped _root_.Topology Matrix

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}
  {D : WallSpectrum} {p : ℂ → P.ComplexDual}

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

theorem Wall.continuous_identify {σ' : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
    {ν ν' : P.ComplexDual} {t : Q.ComplexDual} (hσ : σ = σ') (hν : ν = ν')
    {J : (Ind Q τ t).IntertwiningMap (Ind P σ ν)} (h : Continuous J) :
    Continuous (identify hσ hν J) := by
  subst σ' ν'
  exact h

namespace WeylLift

omit [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain] in
theorem admissible_act (hw : w.rep ∈ R.maximalCompact)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact) :
    Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact := by
  intro n τ hτ
  have hm (k : P.zeroLevi.maximalCompact) : w.levi.symm k.val ∈ Q.zeroLevi.maximalCompact := by
    rw [Q.zeroLevi_maximalCompact]
    change (w.inverseLift.levi k.val : G) ∈ R.maximalCompact
    rw [w.inverseLift.conjM]
    have hk : k.val.val ∈ R.maximalCompact :=
      (SetLike.ext_iff.mp P.zeroLevi_maximalCompact k.val).mp k.property
    exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem
      (R.maximalCompact.inv_mem (R.maximalCompact.inv_mem hw)) hk) (R.maximalCompact.inv_mem hw)
  let f : P.zeroLevi.maximalCompact →* Q.zeroLevi.maximalCompact :=
    (w.levi.symm.toMonoidHom.comp P.zeroLevi.maximalCompact.subtype).codRestrict _ hm
  have hc : Continuous f := (w.levi.symm.continuous.comp continuous_subtype_val).subtype_mk hm
  let := ha n (τ.comp f) (hτ.comp hc)
  apply Submodule.finiteDimensional_of_le
    (S₂ := intertwiners σ.action P.zeroLevi.maximalCompact n (τ.comp f))
  intro T hT k x
  have h := hT (f k) x
  change T (τ (f k) *ᵥ x) = σ.action (w.levi (w.levi.symm k.val)) (T x) at h
  rw [w.levi.apply_symm_apply] at h
  exact h

omit [MeasurableSpace w.domain] in
theorem continuous_returning (B : w.inverseLift.Continuation (w.act σ) η) (ν : P.ComplexDual) :
    Continuous (w.returning (B.value (w.parameter ν))) :=
  continuous_identify (w.inverse_act σ) (w.inverse_parameter ν) (B.continuous_value (w.parameter ν))

/-- The two orders of the unnormalized comparison can be tested in different
pictures and on different accumulating sets of the same admissible line. -/
structure LineTests (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (D : WallSpectrum) (H : P.splitPart) (p : ℂ → P.ComplexDual) : Prop where
  line : CommonLine A B H p
  source : ∃ x, ProductTests D x (fun z => A.value (p z))
    (fun z => w.returning (B.value (w.parameter (p z))))
  target : ∃ y, ProductTests D y (fun z => w.returning (B.value (w.parameter (p z))))
    (fun z => A.value (p z))

set_option maxHeartbeats 800000 in
theorem LineTests.plancherel (h : LineTests A B D H p) (hw : w.rep ∈ R.maximalCompact)
    (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (a : ℂ) : Plancherel D (fun z => A.value (p z))
      (fun z => w.returning (B.value (w.parameter (p z)))) a := by
  obtain ⟨x, hx⟩ := h.source
  obtain ⟨y, hy⟩ := h.target
  exact hx.plancherel hy hσ (fun g => hσ (w.levi g)) ha (admissible_act hw ha)
    (A.curveRegularity hσ h.line.forward) (w.curveRegularity_returning B hσ h.line.backward)
    (fun z => A.continuous_value (p z)) (fun z => continuous_returning B (p z)) a

variable {𝔹 : Type d} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹] {L : Type e} [Group L]
  [TopologicalSpace L] [IsTopologicalGroup L] {S : RealReductiveGroup 𝔹 L}
  {T : ParabolicPair S} {c : OppositeChart w H T}
  [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  {μ₀ : Measure T.nilradicalSubgroup} [IsHaarMeasure μ₀]
  [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]

set_option maxHeartbeats 800000 in
theorem LineTests.normalize (h : LineTests A B D H p) (hc : c.Coordinates μ₀ μ η)
    (hw : w.rep = 1) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η) (hH : H ≠ 0)
    {α : Module.Dual ℝ P.splitPart} (hd : P.IsTraceDual α H)
    (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    ∃ hf hb U V, NormalizedPair (H := H) A B D hσ hf hb U V :=
  hc.normalize_of_inversions hw hσ hμ hη hH h.line
    (h.plancherel (hw.symm ▸ R.maximalCompact.one_mem) hσ ha) hd hi

end WeylLift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
