import Langlands.Stabilization.Ordinary.Spectral.HeightForms
import Langlands.Stabilization.Ordinary.Spectral.ThetaSchwartz
import Langlands.Stabilization.Local.TwistedEpsilonTraces
import Langlands.Stabilization.Local.TwistedConditional

/-! # Ordinary compact theta on the logarithmic heights of a character tower -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open Module MeasureTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.HarmonicAnalysis
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Local.Twisted Langlands.Stabilization.Local.WeightedPadic
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w z

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

theorem full_lattice_basis (hΛ : FullLattice Λ) :
    ∃ n : ℕ, ∃ d : Basis (Fin n) ℤ Λ, LinearIndependent ℝ (fun i => (d i : V)) := by
  obtain ⟨n, b, hb⟩ := hΛ
  subst Λ
  let d : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    b.restrictScalars ℤ
  have hd : LinearIndependent ℝ (fun i => (d i : V)) := by
    have he : (fun i => (d i : V)) = ⇑b := funext fun i => b.restrictScalars_apply ℤ i
    rw [he]
    exact b.linearIndependent
  exact ⟨n, d, hd⟩

theorem rapid_from_full_lattice {W : Type*} [AddCommGroup W] [Module ℝ W] {Γ : AddSubgroup W}
    (hΛ : FullLattice Λ) (e : Γ ≃+ Λ) {c : Λ → ℂ} (hc : RapidlyDecreasing c) :
    RapidlyDecreasing (Λ := Γ) (fun x => c (e x)) := by
  obtain ⟨n, d, hd⟩ := full_lattice_basis hΛ
  exact rapidlyDecreasing_reindex (L := Λ) (D := Γ) d hd e.symm hc

theorem rapid_heightCoefficient (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] {f : RealTorus Λ → ℂ} (hf : TorusSmooth f) :
    RapidlyDecreasing (heightCoefficient σ f) := by
  have he : heightCoefficient σ f = torusCoefficient σ f := by
    funext x
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [he]
  exact rapid_torusCoefficient σ hΛ hf

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {U : ∀ g, SourceLevi (G g) M} {D : PointFamily.{v} U}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
  (Y : CharacterTower H) {O : OrdinaryMaps H}

/-- Smoothness of the weighted characters in the coordinates of each
strict inclusion, restricted to the common trace labels at `l`. -/
def smoothWeightsAt (l : N) : Prop :=
  ∀ g (h : l < g) (i : Y.I l) (f : (G g).tests.Test),
    TorusSmooth (fun s => (Y.model l g h).P.spectrum.weighted (Y.index l g h i) s f)

#check smoothWeightsAt

variable {l : N} (hY : Y.Represents O) (hs : smoothWeightsAt Y l)

include hs in
theorem tower_coefficient_rapid (g : N) (h : l < g) (i : Y.I l) (f : (G g).tests.Test) :
    RapidlyDecreasing (Λ := HeightImage (G l).α) (fun y => Y.coeff l g h i y f) := by
  let B := Y.model l g h
  have hB : FullLattice (heightLattice B.n) := ⟨_, Pi.basisFun ℝ (Fin B.n), rfl⟩
  exact rapid_from_full_lattice hB B.e (rapid_heightCoefficient hB B.σ (hs g h i f))

include hs hY in
theorem schwartz_tower_phi (g : N) (f : (G g).tests.Test) :
    IsSchwartzClass (sourceChart (G l)) (Set.range (Y.trace l)) (O.φ l g f) := by
  by_cases h : l ≤ g
  · rcases h.eq_or_lt with rfl | h
    · rw [O.diagonal]
      exact compact_mem_heightClasses _ (AddEquiv.refl (HeightImage (G l).α)) _ _
    · rintro _ ⟨i, rfl⟩
      have he : classCoefficient (sourceChart (G l)) (Y.trace l i) (O.φ l g f) =
          fun y => Y.coeff l g h i y f := funext (hY l g h f i)
      rw [he]
      exact tower_coefficient_rapid Y hs g h i f
  · rw [O.off _ _ h, LinearMap.zero_apply]
    exact (heightClasses (sourceChart (G l)) (AddEquiv.refl (HeightImage (G l).α))
      (Set.range (Y.trace l))).zero_mem

include hs hY in
theorem schwartz_tower_theta (g : N) (x : (G g).tests.Q) :
    IsSchwartzClass (sourceChart (G l)) (Set.range (Y.trace l)) (S.compactTheta (O.φ l) g x) :=
  compactTheta_mem (heightClasses (sourceChart (G l)) (AddEquiv.refl (HeightImage (G l).α))
    (Set.range (Y.trace l))) S (O.φ l) (schwartz_tower_phi Y hY hs) g x

variable [CharZero F] [OrderBot N] [OrderTop N] {t : LocalTriplet X} {L : SourceLevi X M}
  {C : ComparisonInputs t L} {P : PointMeasures D} {A : StableCoordinates M}
  (R : MeasuredPair.{v,w} C A P O) {e : HeightImage M.α ≃+ Λ}
  {a : HeightImage (G ⊥).α ≃+ Λ} {χ : Y.I ⊥ → Dist M.tests}

include hY in
theorem schwartz_measured_theta (hs₀ : smoothWeightsAt Y ⊥) (hχ : R.Aligned Y e a χ)
    (f : X.tests.Q) : IsSchwartzClass (sourceChart M) (Set.range χ) (R.theta f) := by
  rintro _ ⟨i, rfl⟩
  let q := S.compactTheta (O.φ ⊥) ⊤ (R.top f)
  let c := classCoefficient (sourceChart (G ⊥)) (Y.trace ⊥ i) q
  have hc : RapidlyDecreasing c := schwartz_tower_theta Y hY hs₀ ⊤ (R.top f) _ ⟨i, rfl⟩
  let b := ((Pi.basisFun ℝ (Fin (Y.frame ⊥).n)).restrictScalars ℤ).map
    (Y.frame ⊥).e.symm.toIntLinearEquiv
  have he : classCoefficient (sourceChart M) (χ i) (R.theta f) =
      fun x => c ((a.trans e.symm).symm x) := by
    funext x
    have h := hχ i (e x) q
    rw [e.symm_apply_apply] at h
    exact h
  rw [he]
  exact rapidlyDecreasing_reindex b (heightImage_real_independent b) (a.trans e.symm) hc

end Langlands.Stabilization.Ordinary.Spectral
