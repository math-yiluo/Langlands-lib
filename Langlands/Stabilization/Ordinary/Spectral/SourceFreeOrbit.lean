import Langlands.Stabilization.Ordinary.Spectral.SourceFreeCut

/-! # Orbital spectra at a height modulo torsion -/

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

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {C : SourceCentre X}
  {meas : ∀ z : centralPoints X.G, Measures X z}
  {J : Type} {b : Module.Basis J ℂ (sourceOver X {1})}
  {A : Submodule ℂ ↥C.compactTests} {T Y : Type} [MeasurableSpace T] {dt : Measure T}
  {e : T → Y} {φ : A →ₗ[ℂ] Y → ℂ}
  {a : SourceFreeHeight C}

/-- The classes above a free height that contain a central point. -/
def sourceCentralFibre (C : SourceCentre X) (a : SourceFreeHeight C) :
    Set (SourceHeightQuotient C) :=
  {q | sourceFreeProjection C q = a ∧ ∃ z : centralPoints X.G, sourceHeightClass C z.val = q}

theorem sourceCentralFibre_finite (C : SourceCentre X) (a : SourceFreeHeight C) :
    (sourceCentralFibre C a).Finite :=
  (sourceFreeProjection_finite C a).subset fun _ h => h.1

theorem sourceOrbitForm_free_support (hα : X.α = Iso.refl X.G)
    (f : C.compactTests) (hf : ∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0)
    (z : centralPoints X.G) (hz : sourceFreeClass C z.val ≠ a) (j : J) :
    sourceOrbitForm C meas b z j f = 0 := by
  let hs := finite_sourceHeightClasses C f
  rw [← sourceHeightCut_sum C hα f (s := hs.toFinset) (fun _ hx => hs.mem_toFinset.mpr hx),
    map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := hs.mem_toFinset.mp hq
  refine sourceOrbitForm_support C meas b hα (sourceHeightClass C x) _
    (fun _ h => sourceHeightCut_support C hα _ f h)
    z (fun he => ?_) j
  exact hx (hf x (fun he' => hz ((congrArg (sourceFreeProjection C) he).trans he')))

/-- Fourier densities at one representative per realized height, with
scalar action of the compact central kernel on the sampled transform. -/
structure SourceFreeExpansion (C : SourceCentre X) (meas : ∀ z : centralPoints X.G, Measures X z)
    (b : Module.Basis J ℂ (sourceOver X {1})) (a : SourceFreeHeight C)
    (dt : Measure T) (e : T → Y) {A : Submodule ℂ ↥C.compactTests} (φ : A →ₗ[ℂ] Y → ℂ) : Prop where
  support : ∀ (f : A) x, sourceFreeClass C x ≠ a → f.val.val.val x = 0
  action : ∀ k ∈ (sourceCentralChart X).kernel, ∃ c : ℂ, ∀ f : A, ∃ g : A,
    g.val = sourcePull C k f.val ∧ ∀ t, φ g (e t) = c * φ f (e t)
  density : ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
    ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) A dt e φ (sourceOrbitForm C meas b z j) ρ

namespace SourceFreeExpansion

variable (h : SourceFreeExpansion C meas b a dt e φ)

include h in
theorem proportional {z₀ z : centralPoints X.G}
    (hz : sourceHeightClass C z₀.val = sourceHeightClass C z.val)
    (hd : ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) A dt e φ
      (sourceOrbitForm C meas b z₀ j) ρ) :
    ∃ c : ℂ, ∀ j (f : A), sourceOrbitForm C meas b z j f.val =
      c * sourceOrbitForm C meas b z₀ j f.val := by
  let D := sourceCentralChart X
  obtain ⟨u, hu⟩ := (isHeightProjection_mk D (sourcePeriodGroup C) (D.height z₀) (D.height z)).mp hz
  have ht : D.height (u.val * z₀) = D.height z := (height_mul_left D _ _).trans hu
  have hl := add_left_cancel (show D.origin + D.linear (Additive.ofMul (u.val * z₀)) =
    D.origin + D.linear (Additive.ofMul z) from ht)
  let k := z * (u.val * z₀)⁻¹
  have hk : k ∈ D.kernel := by
    change D.linear (Additive.ofMul (z * (u.val * z₀)⁻¹)) = 0
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, hl, add_neg_cancel]
  let v : C.Z := ⟨u.val.val, u.property⟩
  obtain ⟨c, hc⟩ := h.action k hk
  refine ⟨(C.ζ v : ℂ)⁻¹ * c, fun j f => ?_⟩
  obtain ⟨g, hg, hφ⟩ := hc f
  obtain ⟨ρ, hρ⟩ := hd j
  have hp := sourceOrbitForm_pull C meas b k (u.val * z₀) j f.val
  rw [show k * (u.val * z₀) = z from inv_mul_cancel_right _ _, ← hg] at hp
  refine (hp.trans (sourceOrbitForm_period C meas b v z₀ j g.val)).trans ?_
  rw [mul_assoc]
  apply congrArg ((C.ζ v : ℂ)⁻¹ * ·)
  let R := (sourceOrbitForm C meas b z₀ j).comp A.subtype
  change R g = c * R f
  rw [(hρ g).2, (hρ f).2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change ρ t * φ g (e t) = c * (ρ t * φ f (e t))
  rw [hφ, mul_left_comm]

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [PreconnectedSpace T] [BorelSpace T] [dt.IsHaarMeasure] [dt.InnerRegular]

include h in
theorem orbitalSpectrum (H : SourceHeight X) (hα : X.α = Iso.refl X.G) (par : Set J)
    {W : Type} [Group W] [Fintype W] [MulAction W Y]
    (χ : Y → ℂ) (P : Subalgebra ℂ (Y → ℂ)) (ha : Torus.AffineCharacters W χ e)
    (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ P)
    (hi : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ P)
    (hm : ∀ f, ∀ p ∈ P, (∀ (w : W) x, p (w • x) = p x) → ∃ g, φ g = φ f * p) :
    OrbitalSpectrum (E := ↥C.compactTests)
      (C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par)) A φ := by
  let := (sourceCentralFibre_finite C a).fintype
  have := finite_unipotent_labels H hα b
  let := Fintype.ofFinite J
  choose z hz hd using h.density
  choose ρ hρ using hd
  rw [← sourceOrbitForm_doubleZero H hα]
  refine ⟨T, W, ↥(sourceCentralFibre C a) × J, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, dt, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => (sourceOrbitForm C meas b (z i.1) i.2).comp A.subtype, e, fun i => ρ i.1 i.2, χ, P,
    ?_, fun i => hρ i.1 i.2, ha, hχ, hi, hm⟩
  intro f hf
  refine mem_localDoubleZero.mpr fun y j => ?_
  by_cases hy : sourceFreeClass C y.val = a
  · let q : sourceCentralFibre C a := ⟨sourceHeightClass C y.val, hy, y, rfl⟩
    obtain ⟨c, hc⟩ := h.proportional (z := y) (hz q) (fun j => ⟨_, hρ q j⟩)
    exact (hc j f).trans ((congrArg (c * ·) (hf (q, j))).trans (mul_zero c))
  · exact sourceOrbitForm_free_support hα f.val (h.support f) y hy j

end SourceFreeExpansion
end Langlands.Stabilization.Ordinary.Spectral
