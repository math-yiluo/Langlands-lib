import Langlands.Stabilization.Ordinary.Spectral.CentralHeights

/-! Continuous trace profiles on joint heights modulo central shifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6600

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals Langlands.FiniteVectors
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights.Stages

open KernelRank CentralDatum.Level MeasuredSection
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain finite_fibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level} [LocallyOfFiniteType G.X.hom]
    [MeasurableSpace (Shifts L)] [MeasurableSpace (CentralHeights.Quotient L)]
    {dy : ∀ v, Measure (localKernel L v)} [∀ v, (dy v).IsHaarMeasure]
    {m : L.Measures} {dn : Measure (kernel L)} [dn.IsHaarMeasure]
    (W : Stages L dy m dn) {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}
    (R : Factors.Realization m Q) (π : L.Unitary.{0})

/-- Integrate the joint fibre trace over the shifts left by central projection. -/
def profile (f : C_c(L.Domain, ℂ)) (g : L.Domain) : ℂ :=
  ∫ x, fibreTrace L dy π f (g * (W.shifts.sectionAt x).val) ∂W.shifts.base

include R in
theorem represent (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    (∀ g : L.Domain, Integrable (fun x => fibreTrace L dy π f (g * (W.shifts.sectionAt x).val))
      W.shifts.base) ∧
    ∃ a : C_c(L.Domain, ℂ), W.profile π f = cosetIntegral (kernel L) dn a ∧
      (∫ g, a g ∂m.dg) = operatorTrace (π.val.integratedLinear m.dg f) := by
  obtain ⟨a,ha⟩ := common_trace (Factors.subgroup Q) f π.val hf (R.admissible π)
  have he (g : L.Domain) : fibreTrace L dy π f g = ∫ u, a u ∂fibreMeasure L dy g :=
    ha _ (left_fibre L dy Q g)
  refine ⟨fun g => ?_,a,funext fun g => ?_,(ha _ (fun k => measurePreserving_mul_left m.dg k.val)).symm⟩
  · simp only [he]
    exact (W.iterate a g).1
  · simp only [profile,he]
    exact (W.iterate a g).2

include R in
theorem regular (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    Continuous (W.profile π f) ∧ ∀ g (n : kernel L), W.profile π f (g * n.val) = W.profile π f g := by
  have := m.lc
  obtain ⟨a,ha,-⟩ := (W.represent R π f hf).2
  rw [ha]
  exact ⟨continuous_cosetIntegral _ _ (closed L) _,cosetIntegral_mul _ _ _⟩

private theorem sigma (L : A.Level) [LocallyCompactSpace L.Domain]
    (dn : Measure (kernel L)) [dn.IsHaarMeasure] : SigmaFinite dn := by
  have : LocallyCompactSpace (kernel L) := (closed L).locallyCompactSpace
  have : SecondCountableTopology (kernel L) := TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

include R in
theorem integral (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    Integrable (fun x => W.profile π f (W.heights.sectionAt x)) W.heights.base ∧
    (∫ x, W.profile π f (W.heights.sectionAt x) ∂W.heights.base) =
      operatorTrace (π.val.integratedLinear m.dg f) := by
  have := m.lc
  have := sigma L dn
  obtain ⟨a,ha,he⟩ := (W.represent R π f hf).2
  rw [ha,← he]
  exact W.heights.decompose (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport)

omit [dn.IsHaarMeasure] in
theorem profile_test (w : HeightWeight L) (f : C_c(L.Domain, ℂ)) (g : L.Domain) :
    W.profile π (w.test f) g = w.value g * W.profile π f g := by
  simp only [profile,w.trace,invariant,integral_const_mul]

include R in
private theorem pair (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ))
    (a : C_c(L.Domain, ℂ)) (ha : W.profile π f = cosetIntegral (kernel L) dn a)
    (w : HeightWeight L) :
    (∫ g, w.value g * a g ∂m.dg) = operatorTrace (π.val.integratedLinear m.dg (w.test f)) := by
  have := m.lc
  have := sigma L dn
  rw [← (W.heights.weighted a w.value (invariant L w)).2,← ha,
    ← (W.integral R π (w.test f) (w.finite f hf)).2]
  simp only [profile_test]

include R in
/-- Fixed `dn` suffices. The two tests may use different compact factors,
local Haar normalizations and measured sections. -/
theorem profile_eq {dy' : ∀ v, Measure (localKernel L v)} [∀ v, (dy' v).IsHaarMeasure]
    (W' : Stages L dy' m dn) {Q' : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}
    (R' : Factors.Realization m Q') (f g : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ))
    (hg : IsFiniteVector (left (Factors.subgroup Q')) (g : L.Domain → ℂ))
    (he : CentralLift.project m.dz L.character f = CentralLift.project m.dz L.character g) :
    W.profile π f = W'.profile π g := by
  have := m.lc
  have := sigma L dn
  let := m.quot
  obtain ⟨a,ha,-⟩ := (W.represent R π f hf).2
  obtain ⟨b,hb,-⟩ := (W'.represent R' π g hg).2
  rw [ha,hb]
  apply W.heights.determine (closed L)
  intro w hw
  let v := weight L w hw
  refine (W.pair R π f hf a ha v).trans (Eq.trans ?_ (W'.pair R' π g hg b hb v).symm)
  apply congrArg operatorTrace
  apply π.val.integrated_eq_of_project_eq m.dg m.dz L.character L.centre_le π.property m.compat
  funext y
  rw [v.project,v.project,he]

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights.Stages

#check Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct.CentralHeights.Stages.profile
