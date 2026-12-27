import Langlands.Stabilization.Ordinary.Spectral.OrbitalDescent
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # Central projection of ordinary orbital slices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {ι : Type*} {O : OrbitalChart D ι}
  {Z : Subgroup G} [SMul Z ι] (H : OrbitalTranslation O Z) (S : Set ι)
  [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

include H in
theorem eval_compactAverage (f : SchwartzBruhat G) (i : S) :
    (centralCompactTests O Z ω.toMonoidHom S).orbital i (centralCompactAverage D ω dz hZ hc hD f) =
      ∫ z : Z, (ω z : ℂ) * O.compact.eval (z • i.val) (O.compact.classOf f) ∂dz := by
  let g : cosetTests D (QuotientAddGroup.mk' (centralPeriods D Z)) :=
    ⟨D.includeTest f, fun _ => ⟨f, fun _ _ => rfl⟩⟩
  have he := (orbital_centralAcAverage ω hD (isHeightProjection_mk D Z) dz hZ hc H g i.val).2
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [← O.eval_ofCompact]
  rfl

/-- Compact central averaging on orbital classes, evaluated on the chosen
indices `S`. -/
def centralOrbitalProjection : O.compact.Q →ₗ[ℂ] (centralCompactTests O Z ω.toMonoidHom S).Q :=
  O.compact.kernel.liftQ
    ((centralCompactTests O Z ω.toMonoidHom S).classOf.comp
      (centralCompactAverage D ω dz hZ hc hD)) (by
    intro f hf
    have he : O.compact.classOf f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    apply (orbitalQuotient _).2
    intro i
    change (centralCompactTests O Z ω.toMonoidHom S).orbital i _ = _
    rw [eval_compactAverage H S ω dz hZ hc hD, he]
    simp)

theorem centralOrbitalProjection_mk (f : SchwartzBruhat G) :
    centralOrbitalProjection H S ω dz hZ hc hD (O.compact.classOf f) =
      (centralCompactTests O Z ω.toMonoidHom S).classOf
        (centralCompactAverage D ω dz hZ hc hD f) := rfl

theorem centralOrbitalProjection_surjective :
    Function.Surjective (centralOrbitalProjection H S ω dz hZ hc hD) := by
  intro x
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨f, rfl⟩ := surjective_centralCompactAverage D ω dz hZ hc hD φ
  exact ⟨O.compact.classOf f, rfl⟩

theorem eval_centralOrbitalProjection (x : O.compact.Q) (i : S) :
    (centralCompactTests O Z ω.toMonoidHom S).eval i (centralOrbitalProjection H S ω dz hZ hc hD x) =
      ∫ z : Z, (ω z : ℂ) * O.compact.eval (z • i.val) x ∂dz := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  exact eval_compactAverage H S ω dz hZ hc hD f i

theorem centralOrbitalProjection_translate (z : Z) (f : SchwartzBruhat G) :
    centralOrbitalProjection H S ω dz hZ hc hD
      (O.compact.classOf (TestFunction.leftTranslate z.val f)) =
      (ω z : ℂ) • centralOrbitalProjection H S ω dz hZ hc hD (O.compact.classOf f) := by
  rw [centralOrbitalProjection_mk, centralOrbitalProjection_mk, ← map_smul]
  apply congrArg
  apply Subtype.ext
  apply Subtype.ext
  have e := congrArg (fun t : CentralCharacterTest Z ω => t.val)
    (average_leftTranslate hZ hc ω dz z f)
  exact e

theorem centralOrbitalProjection_component (x : (centralTests O Z ω.toMonoidHom).Q) (b : B) :
    centralOrbitalProjection H S ω dz hZ hc hD
      (O.component b (centralToAlmost O Z ω.toMonoidHom x)) =
        (dz.real (shiftFibre D Z 0 0) : ℂ) • centralComponent O S b x := by
  apply (orbitalQuotient _).2
  intro i
  rw [eval_centralOrbitalProjection, map_smul, smul_eq_mul, eval_centralComponent]
  let u := (centralTests O Z ω.toMonoidHom).eval i.val x
  have he (z : Z) : (ω z : ℂ) * O.compact.eval (z • i.val)
      (O.component b (centralToAlmost O Z ω.toMonoidHom x)) =
      (shiftFibre D Z (O.ht i.val) b).indicator (fun _ => u) z := by
    rw [O.eval_component, H.height, eval_centralToAlmost, eval_smul (H.central ω.toMonoidHom),
      mul_left_comm, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    by_cases hz : z ∈ shiftFibre D Z (O.ht i.val) b
    · rw [Set.indicator_of_mem hz]
      simp [point, show O.ht i.val + D.linear (Additive.ofMul z.val) = b from hz, u]
    · rw [Set.indicator_of_notMem hz]
      simp [point, show O.ht i.val + D.linear (Additive.ofMul z.val) ≠ b from hz]
  simp_rw [he]
  rw [integral_indicator_const _ (isCompact_shiftFibre D hD _ _).measurableSet, Complex.real_smul]
  by_cases hy : O.ht i.val ∈ centralSaturation D Z id {b}
  · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul,
      shiftFibre_mass D dz (isHeightProjection_mk D Z)
        (((isHeightProjection_mk D Z).mem_saturation _ _).mp hy)]
  · have hem : shiftFibre D Z (O.ht i.val) b = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => hy ⟨z, hz⟩
    rw [Set.indicator_of_notMem hy, hem]
    simp

include hD in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space G] [Z.Normal] [BorelSpace Z] in
theorem shiftFibre_mass_pos : 0 < dz.real (shiftFibre D Z 0 0) := by
  have ho : IsOpen (shiftFibre D Z 0 0) :=
    (((D.loc.comp_continuous continuous_subtype_val).comp ((0 : B) + ·)).isClopen_fiber 0).isOpen
  have hn : (shiftFibre D Z 0 0).Nonempty := ⟨1, by simp [shiftFibre]⟩
  exact ENNReal.toReal_pos (ho.measure_pos dz hn).ne' (isCompact_shiftFibre D hD 0 0).measure_ne_top

theorem matching_centralOrbitalProjection
    (T : (centralCompactTests O Z ω.toMonoidHom S).Q →ₗ[ℂ] ℂ)
    {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)}
    (ht : T.comp (centralOrbitalProjection H S ω dz hZ hc hD) ∈ temp) :
    T.comp (centralOrbitalProjection H S ω dz hZ hc hD) ∈ matchingForms O Z ω.toMonoidHom temp := by
  refine ⟨ht, fun z f => ?_⟩
  rw [LinearMap.comp_apply, centralOrbitalProjection_translate, map_smul]
  rfl

theorem rapid_centralComponent_iff {Q : Type*} [SeminormedAddCommGroup Q]
    (s : Q → B) (T : (centralCompactTests O Z ω.toMonoidHom S).Q →ₗ[ℂ] ℂ)
    (x : (centralTests O Z ω.toMonoidHom).Q) :
    (fun a => T (centralComponent O S (s a) x)) ∈ rapidSequences Q ↔
    centralClassCoefficient O s (T.comp (centralOrbitalProjection H S ω dz hZ hc hD)) x ∈
      rapidSequences Q := by
  have h : centralClassCoefficient O s (T.comp (centralOrbitalProjection H S ω dz hZ hc hD)) x =
      (dz.real (shiftFibre D Z 0 0) : ℂ) • (fun a => T (centralComponent O S (s a) x)) := by
    funext a
    exact (congrArg T (centralOrbitalProjection_component H S ω dz hZ hc hD x (s a))).trans
      (map_smul T _ _)
  rw [h]
  exact ((rapidSequences Q).smul_mem_iff (Complex.ofReal_ne_zero.mpr
    (shiftFibre_mass_pos dz hD).ne')).symm

end Langlands.Stabilization.Ordinary.Spectral
