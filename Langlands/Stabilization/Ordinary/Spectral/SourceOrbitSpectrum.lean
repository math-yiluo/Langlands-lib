import Langlands.Stabilization.Ordinary.Spectral.SourceOrbitTranslation

/-! # Orbital spectra on a fixed component of ordinary source tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Geometric
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions CentralTranslation
open MeasureTheory HeightChart

/-- Fourier density for the restriction of an ambient form to a component. -/
abbrev ComponentDensity {E : Type*} [AddCommGroup E] [Module ℂ E] {T Y : Type}
    [MeasurableSpace T] (A : Submodule ℂ E) (dt : Measure T) (e : T → Y)
    (φ : A →ₗ[ℂ] Y → ℂ) (J : E →ₗ[ℂ] ℂ) (ρ : T → ℂ) : Prop :=
  FourierDensity dt e φ (J.comp A.subtype) ρ

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C : SourceCentre X}
  {meas : ∀ z : centralPoints X.G, Measures X z}
  {J : Type} {b : Module.Basis J ℂ (sourceOver X {1})}
  {A : Submodule ℂ ↥C.compactTests} {T Y : Type} [MeasurableSpace T] {dt : Measure T}
  {e : T → Y} {φ : A →ₗ[ℂ] Y → ℂ}
  {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ] {L : HeightChart (centralPoints X.G) Λ}
  {q : valuationLattice X.G ⧸ centralPeriods (sourceCentralChart X) (sourcePeriodGroup C)}

/-- Spectral data at one height. A density need only be supplied at one
central point of the prescribed class when the class meets the centre. -/
structure SourceOrbitExpansion (C : SourceCentre X) (meas : ∀ z : centralPoints X.G, Measures X z)
    (b : Module.Basis J ℂ (sourceOver X {1})) (L : HeightChart (centralPoints X.G) Λ)
    (q : valuationLattice X.G ⧸ centralPeriods (sourceCentralChart X) (sourcePeriodGroup C))
    (dt : Measure T) (e : T → Y) {A : Submodule ℂ ↥C.compactTests} (φ : A →ₗ[ℂ] Y → ℂ) : Prop where
  support : ∀ (f : A) x, sourceHeightClass C x ≠ q → f.val.val.val x = 0
  stable : ∀ k ∈ (sourceCentralChart X).kernel, ∀ f : A, sourcePull C k f.val ∈ A
  action : ∃ (ω : centralPoints X.G → ℂ) (τ : T → Λ → ℂ), (∀ t, τ t 0 = 1) ∧
    ∀ k, ∀ hk : k ∈ (sourceCentralChart X).kernel, ∀ (f : A) t,
      φ ⟨sourcePull C k f.val, stable k hk f⟩ (e t) =
        ω k * τ t (L.linear (Additive.ofMul k)) * φ f (e t)
  density : (∃ z : centralPoints X.G, sourceHeightClass C z.val = q) →
    ∃ z : centralPoints X.G, sourceHeightClass C z.val = q ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) A dt e φ (sourceOrbitForm C meas b z j) ρ

namespace SourceOrbitExpansion

variable (hα : X.α = Iso.refl X.G) (h : SourceOrbitExpansion C meas b L q dt e φ)

include hα h in
theorem all_densities (z : centralPoints X.G) (j : J) :
    ∃ ρ, ComponentDensity (E := ↥C.compactTests) A dt e φ (sourceOrbitForm C meas b z j) ρ := by
  by_cases hz : sourceHeightClass C z.val = q
  · obtain ⟨z₀, h₀, hr⟩ := h.density ⟨z, hz⟩
    obtain ⟨ρ, hρ⟩ := hr j
    let D := sourceCentralChart X
    obtain ⟨u, hu⟩ := (isHeightProjection_mk D (sourcePeriodGroup C) (D.height z₀) (D.height z)).mp
      (h₀.trans hz.symm)
    have hd : D.height (u.val * z₀) = D.height z := (height_mul_left D _ _).trans hu
    have hl := add_left_cancel (show D.origin + D.linear (Additive.ofMul (u.val * z₀)) =
      D.origin + D.linear (Additive.ofMul z) from hd)
    let k := z * (u.val * z₀)⁻¹
    have hk : k ∈ D.kernel := by
      change D.linear (Additive.ofMul (z * (u.val * z₀)⁻¹)) = 0
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hl, add_neg_cancel]
    obtain ⟨ω, τ, hτ, ha⟩ := h.action
    let v : C.Z := ⟨u.val.val, u.property⟩
    let c := (C.ζ v : ℂ)⁻¹ * ω k
    refine ⟨fun t => c * ρ t, fun f => ?_⟩
    let g : A := ⟨sourcePull C k f.val, h.stable k hk f⟩
    have he : sourceOrbitForm C meas b z j f.val =
        (C.ζ v : ℂ)⁻¹ * sourceOrbitForm C meas b z₀ j g.val := by
      have hp := sourceOrbitForm_pull C meas b k (u.val * z₀) j f.val
      rw [show k * (u.val * z₀) = z from inv_mul_cancel_right _ _] at hp
      exact hp.trans (sourceOrbitForm_period C meas b v z₀ j g.val)
    constructor
    · simp only [mul_assoc]
      exact (hρ f).1.const_mul c
    · change sourceOrbitForm C meas b z j f.val = _
      rw [he]
      have hv : sourceOrbitForm C meas b z₀ j g.val = ∫ t, ρ t * φ g (e t) ∂dt := (hρ g).2
      rw [hv, ← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      have ht : φ g (e t) = ω k * φ f (e t) := by
        rw [show φ g (e t) = _ from ha k hk f t,
          zero_on_compact_height_kernel D L (sourceCentralChart_compact X) k hk, hτ, mul_one]
      change (C.ζ v : ℂ)⁻¹ * (ρ t * φ g (e t)) = c * ρ t * φ f (e t)
      rw [ht]
      dsimp only [c]
      ring
  · refine ⟨fun _ => 0, fun f => ?_⟩
    simp only [zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, sourceOrbitForm_support C meas b hα q f.val (h.support f) z hz j⟩

include hα h in
theorem slice : CentralOrbitSlice (E := ↥C.compactTests) (sourceCentralChart X) L
    (sourcePeriodGroup C) q (sourceOrbitForm C meas b) dt e φ := by
  refine ⟨sourceCentralChart_compact X, fun z hz j f =>
    sourceOrbitForm_support C meas b hα q f.val (h.support f) z hz j, ?_, ?_,
    h.all_densities hα⟩
  · intro u
    let v : C.Z := ⟨u.val.val, u.property⟩
    exact ⟨(C.ζ v : ℂ)⁻¹, fun z j f => sourceOrbitForm_period C meas b v z j f.val⟩
  · obtain ⟨ω, τ, hτ, ha⟩ := h.action
    exact ⟨ω, τ, hτ, fun k hk f => ⟨⟨_, h.stable k hk f⟩,
      fun z j => sourceOrbitForm_pull C meas b k z j f.val, ha k hk f⟩⟩

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [PreconnectedSpace T] [BorelSpace T] [dt.IsHaarMeasure] [dt.InnerRegular]

include hα h in
theorem orbitalSpectrum (H : SourceHeight X) (par : Set J)
    {W : Type} [Group W] [Fintype W] [MulAction W Y]
    (χ : Y → ℂ) (P : Subalgebra ℂ (Y → ℂ)) (ha : Torus.AffineCharacters W χ e)
    (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ P)
    (hi : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ P)
    (hm : ∀ f, ∀ p ∈ P, (∀ (w : W) x, p (w • x) = p x) → ∃ g, φ g = φ f * p) :
    OrbitalSpectrum (E := ↥C.compactTests)
      (C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par)) A φ := by
  have := finite_unipotent_labels H hα b
  rw [← sourceOrbitForm_doubleZero H hα]
  exact (h.slice hα).orbitalSpectrum χ P ha hχ hi hm

end SourceOrbitExpansion
end Langlands.Stabilization.Ordinary.Spectral
