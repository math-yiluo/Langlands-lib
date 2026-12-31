import Langlands.Stabilization.Ordinary.Spectral.SourceTraceAverage
import Langlands.Stabilization.Ordinary.Spectral.LaurentTorus
import Langlands.Representation.Hecke.DoubleCosetSandwich
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Double cosets and orbit sums for the trace transform -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v

namespace Torus

variable (I W : Type) [Fintype I] [Group W] [MulAction W (I → ℂˣ)]

/-- Invariant Laurent polynomials, viewed as functions on a complex torus. -/
def invariantLaurent : Submodule ℂ ((I → ℂˣ) → ℂ) where
  carrier := {p | p ∈ laurentAlgebra I ∧ ∀ (w : W) y, p (w • y) = p y}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨add_mem hp hq, fun w y => by simp only [Pi.add_apply, hp', hq']⟩
  smul_mem' := by
    rintro c p ⟨hp, hp'⟩
    exact ⟨(laurentAlgebra I).toSubmodule.smul_mem c hp, fun w y => by simp only [Pi.smul_apply, hp']⟩

variable {I} [Fintype W]

/-- Sum with multiplicities over the finite group. -/
def groupSum : ((I → ℂˣ) → ℂ) →ₗ[ℂ] ((I → ℂˣ) → ℂ) where
  toFun p y := ∑ w : W, p (w • y)
  map_add' p q := by ext y; simp [Finset.sum_add_distrib]
  map_smul' c p := by ext y; simp [Finset.mul_sum]

theorem invariantLaurent_le {S : Submodule ℂ ((I → ℂˣ) → ℂ)}
    (hs : ∀ m, groupSum W (monomial m) ∈ S) : invariantLaurent I W ≤ S := by
  have h : (laurentAlgebra I).toSubmodule ≤ S.comap (groupSum W) := by
    rw [laurent_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hs m)
  rintro p ⟨hp, hw⟩
  have hsum : groupSum W p = (Fintype.card W : ℂ) • p := by
    ext y
    change ∑ w : W, p (w • y) = _
    simp [hw]
  have hc : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : groupSum W p ∈ S := h hp
  rw [hsum] at hm
  simpa only [inv_smul_smul₀ hc] using S.smul_mem (Fintype.card W : ℂ)⁻¹ hm

end Torus

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) {I : Type} [Fintype I]
  (outside : Set (Distribution (rationalPoints X.G)))
  (φ : (I → ℂˣ) → Distribution (rationalPoints X.G))

/-- Compact tests need only be checked on individual double cosets. In the
opposite direction the tests lifting orbit sums may have varying levels. -/
structure SourceCosetImage (W : Type) [Group W] [MulAction W (I → ℂˣ)] [Fintype W] : Prop where
  regular : ∀ (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G))) g,
    (fun y => φ y (Character.cornerTestFunction X.D.dg K hK
      (HeckeAlgebra.Corner.doubleCoset K hK X.D.dg g))) ∈ Torus.invariantLaurent I W
  lift : ∀ m, ∃ f : SchwartzBruhat (rationalPoints X.G), (∀ U ∈ outside, U f = 0) ∧
    ∀ y, φ y f = Torus.groupSum W (Torus.monomial m) y

namespace SourceCosetImage

variable {outside φ} {W : Type} [Group W] [MulAction W (I → ℂˣ)] [Fintype W]
  (H : SourceCosetImage outside φ W)

include H in
theorem forward (f : SchwartzBruhat (rationalPoints X.G)) :
    (fun y => φ y f) ∈ Torus.invariantLaurent I W := by
  obtain ⟨K, _, hK, hf⟩ := TestFunction.commonCompactOpenBiInvariance (rationalPoints X.G) {f} ⊤
  let L : HeckeAlgebra.Corner X.D.dg K hK →ₗ[ℂ] ((I → ℂˣ) → ℂ) :=
    (LinearMap.pi φ).comp ((TestFunction.biInvariant K.toSubgroup K.toSubgroup).subtype.comp
      (HeckeAlgebra.Corner.toBiInvariant X.D.dg K hK).toLinearMap)
  have h : ⊤ ≤ (Torus.invariantLaurent I W).comap L := by
    rw [← HeckeAlgebra.Corner.span_range_doubleCoset K hK X.D.dg]
    exact Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact H.regular K hK g)
  let t : HeckeAlgebra.Corner X.D.dg K hK := ⟨f, hf f (Finset.mem_singleton_self _)⟩
  exact h (show t ∈ ⊤ from trivial)

include H in
theorem realize {p : (I → ℂˣ) → ℂ} (hp : p ∈ Torus.invariantLaurent I W) :
    ∃ f : SchwartzBruhat (rationalPoints X.G), (∀ U ∈ outside, U f = 0) ∧ ∀ y, φ y f = p y := by
  let T : Submodule ℂ (SchwartzBruhat (rationalPoints X.G)) := ⨅ U ∈ outside, LinearMap.ker U
  let L : T →ₗ[ℂ] ((I → ℂˣ) → ℂ) := (LinearMap.pi φ).comp T.subtype
  have h : Torus.invariantLaurent I W ≤ LinearMap.range L := by
    apply Torus.invariantLaurent_le
    intro m
    obtain ⟨f, hf, hm⟩ := H.lift m
    exact ⟨⟨f, by simpa only [T, Submodule.mem_iInf, LinearMap.mem_ker] using hf⟩, funext hm⟩
  obtain ⟨f, he⟩ := h hp
  exact ⟨f.val, by simpa only [T, Submodule.mem_iInf, LinearMap.mem_ker] using f.property, congrFun he⟩

include H in
theorem image (ho : ∀ V ∈ outside, ∃ ω, V ∈ sourceCharacterSpan.{v} C ω)
    (hi : ∀ y, ∃ ω, φ y ∈ sourceCharacterSpan.{v} C ω) :
    SourcePaleyWiener C hα outside φ (Torus.laurentAlgebra I) W := by
  rw [sourcePaleyWiener_iff_compact C hα outside φ _ W ho hi]
  intro p
  constructor
  · rintro ⟨f, _, he⟩
    rw [← funext he]
    exact H.forward f
  · exact H.realize

end SourceCosetImage
end Langlands.Stabilization.Ordinary.Spectral
