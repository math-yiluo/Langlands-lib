import Langlands.Stabilization.Ordinary.Spectral.AuxiliaryHeight
import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitalProjection
import Langlands.Stabilization.Ordinary.Spectral.CentralTheta

/-! # Compact projected height cutoffs on central orbital classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open CompactSystem

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r k t z

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {E : Type z} [NormedAddCommGroup E] {Γ : AddSubgroup E}
  {D : HeightChart M Γ} {I : Type*} (O : OrbitalChart D I)
  {Z : Subgroup M} {ζ : Z →* Circle} (S : Set I)

/-- Compact slice indexed by a class of heights modulo central periods. -/
def quotientComponent (q : Γ ⧸ centralPeriods D Z) :
    (centralTests O Z ζ).Q →ₗ[ℂ] (centralCompactTests O Z ζ S).Q :=
  centralComponent O S (Function.surjInv (QuotientAddGroup.mk'_surjective (centralPeriods D Z)) q)

theorem eval_quotientComponent (q : Γ ⧸ centralPeriods D Z)
    (x : (centralTests O Z ζ).Q) (i : S) :
    (centralCompactTests O Z ζ S).eval i (quotientComponent O S q x) =
      point q (QuotientAddGroup.mk (O.ht i.val)) * (centralTests O Z ζ).eval i.val x := by
  classical
  rw [quotientComponent, eval_centralComponent]
  let s := Function.surjInv (QuotientAddGroup.mk'_surjective (centralPeriods D Z))
  have hs : QuotientAddGroup.mk' (centralPeriods D Z) (s q) = q := Function.surjInv_eq _ _
  have he : O.ht i.val ∈ centralSaturation D Z id {s q} ↔
      QuotientAddGroup.mk (O.ht i.val) = q := by
    rw [(isHeightProjection_mk D Z).mem_saturation, hs]
    rfl
  by_cases h : O.ht i.val ∈ centralSaturation D Z id {s q}
  · rw [Set.indicator_of_mem h]
    simp [point, he.mp h]
  · rw [Set.indicator_of_notMem h]
    simp [point, mt he.mpr h]

theorem quotientComponent_mk (b : Γ) :
    quotientComponent O S (ζ := ζ) (QuotientAddGroup.mk b) = centralComponent O S b := by
  apply LinearMap.ext
  intro x
  apply (orbitalQuotient _).2
  intro i
  rw [eval_quotientComponent, eval_centralComponent]
  have he : O.ht i.val ∈ centralSaturation D Z id {b} ↔
      QuotientAddGroup.mk (O.ht i.val) = (QuotientAddGroup.mk b : Γ ⧸ centralPeriods D Z) :=
    (isHeightProjection_mk D Z).mem_saturation _ _
  by_cases h : O.ht i.val ∈ centralSaturation D Z id {b}
  · rw [Set.indicator_of_mem h]
    simp [point, he.mp h]
  · rw [Set.indicator_of_notMem h]
    simp [point, mt he.mpr h]

/-- Central classes giving rapidly decreasing compact component values. -/
def centralHeightClasses (ψ : Set ((centralCompactTests O Z ζ S).Q →ₗ[ℂ] ℂ)) :
    Submodule ℂ (centralTests O Z ζ).Q where
  carrier := {x | ∀ T ∈ ψ, (fun q => T (quotientComponent O S q x)) ∈
    rapidSequences (Γ ⧸ centralPeriods D Z)}
  zero_mem' := by
    intro T _
    simp only [map_zero]
    exact (rapidSequences _).zero_mem
  add_mem' := by
    intro x y hx hy T ht
    simp only [map_add]
    exact (rapidSequences _).add_mem (hx T ht) (hy T ht)
  smul_mem' := by
    intro c x hx T ht
    simp only [map_smul]
    exact (rapidSequences _).smul_mem c (hx T ht)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology Γ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : AuxiliaryHeight (centralPeriods D Z) V)

/-- Projected height cutoff, summing all central components over the ordinary height. -/
def projectedComponent (y : V) :
    (centralTests O Z ζ).Q →ₗ[ℂ] (centralCompactTests O Z ζ S).Q :=
  ∑ q ∈ A.fibre y, quotientComponent O S q

theorem eval_projectedComponent (y : V) (x : (centralTests O Z ζ).Q) (i : S) :
    (centralCompactTests O Z ζ S).eval i (projectedComponent O S A y x) =
      point y (A.proj (O.ht i.val)) * (centralTests O Z ζ).eval i.val x := by
  classical
  rw [projectedComponent, LinearMap.sum_apply, map_sum]
  simp_rw [eval_quotientComponent]
  let q : Γ ⧸ centralPeriods D Z := QuotientAddGroup.mk (O.ht i.val)
  have hq : A.height q = A.proj (O.ht i.val) := rfl
  by_cases h : A.height q = y
  · rw [Finset.sum_eq_single_of_mem q ((A.mem_fibre _ _).mpr h)]
    · rw [← hq, h]
      simp [point, q]
    intro j _ hj
    simp [point, show QuotientAddGroup.mk (O.ht i.val) ≠ j from Ne.symm hj]
  · rw [Finset.sum_eq_zero]
    · simp [point, ← hq, h]
    intro j hj
    have hn : q ≠ j := fun he => h (he ▸ (A.mem_fibre _ _).mp hj)
    simp [point, show QuotientAddGroup.mk (O.ht i.val) ≠ j from hn]

theorem decreasing_projectedComponent [FiniteDimensional ℝ V] (Λ : AddSubgroup V)
    {ψ : Set ((centralCompactTests O Z ζ S).Q →ₗ[ℂ] ℂ)}
    {x : (centralTests O Z ζ).Q} (hx : x ∈ centralHeightClasses O S ψ)
    {T : (centralCompactTests O Z ζ S).Q →ₗ[ℂ] ℂ} (ht : T ∈ ψ) :
    RapidlyDecreasing (Λ := Λ) (fun y => T (projectedComponent O S A y x)) := by
  simp only [projectedComponent, LinearMap.sum_apply, map_sum]
  exact A.decreasing_sum (hx T ht) Λ

open Langlands.Stabilization.Local.Spectral

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {J : ι → LeviChart.{u,t,v}}
  {B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {j : ι} {C : Subgroup (J j).G} [SMul Z I]
  {K : CompactSystem (fun i => (J i).orb.compact)}
  {R₀ : StableSystem.{u,v,w,r,k} (fun i => (J i).orb.compact) B W}
  {φ : ∀ i, SchwartzBruhat (J i).G →ₗ[ℂ] U}
  [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
  [C.Normal] [MeasurableSpace C] [BorelSpace C]

theorem CentralTheta.mem_centralHeightClasses {O : OrbitalChart D I}
    {P : CentralHeightProjection (J j).height D C Z} {p : U →ₗ[ℂ] O.almost.Q}
    (R : CentralTheta P O K R₀ φ p)
    (H : OrbitalTranslation O Z) (ω : SmoothUnitaryCharacter Z) (χ : SmoothUnitaryCharacter C)
    (hr : ∀ c, ω (P.central c) = χ c)
    (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set M)) (hc : Z ≤ Subgroup.center M)
    (dc : Measure C) [dc.IsHaarMeasure] (hC : IsClosed (C : Set (J j).G))
    (hcentral : C ≤ Subgroup.center (J j).G)
    (hΓ : FullLattice Γ) (σ : Measure (RealTorus Γ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {κ : Type z} (coroot : κ → E) {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)}
    (hφ : ∀ i f, ∀ T ∈ matchingForms O Z ω.toMonoidHom temp,
      IsWeightedFourier σ coroot (fun x => T (O.component x (p (φ i f)))))
    {ψ : Set ((centralCompactTests O Z ω.toMonoidHom S).Q →ₗ[ℂ] ℂ)}
    (hψ : ∀ T ∈ ψ, T.comp (centralOrbitalProjection H S ω dz hZ hc P.compact_target) ∈ temp)
    (F : CentralCharacterTest C χ) :
    R.central H ω χ hr dz hZ hc dc hC hcentral F ∈ centralHeightClasses O S ψ := by
  intro T ht
  let s := Function.surjInv (QuotientAddGroup.mk'_surjective (centralPeriods D Z))
  have hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods D Z)) :=
    fun q => Function.surjInv_eq _ q
  apply (rapid_centralComponent_iff H S ω dz hZ hc P.compact_target s T _).mpr
  exact R.rapid (ω := ω) (χ := χ) (dz := dz) (dc := dc) (hZ := hZ) (hc := hc)
    (hC := hC) (hcentral := hcentral) H hr hΓ σ coroot hφ hs
    (matching_centralOrbitalProjection H S ω dz hZ hc P.compact_target T (hψ T ht)) F

end Langlands.Stabilization.Ordinary.Spectral
