import Langlands.Stabilization.Ordinary.Spectral.EndoscopicDensity
import Langlands.Stabilization.Ordinary.Spectral.SourceLaurentSpectrum

/-! # Ordinary Fourier pieces on the source in a second spectral basis -/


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
universe r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (outside : Set (Distribution (rationalPoints X.G)))
  {I : Type} [Fintype I] (φ : (I → ℂˣ) → Distribution (rationalPoints X.G))
  (dt : Measure (I → Circle)) (a : SourceFreeHeight C)

/-- An ordinary integral on the component, with a change of spectral basis
modulo the outside distributions. The affine maps have surjective linear part. -/
def sourceSpectralPieces : Set (sourceFreeComponent C hα a outside →ₗ[ℂ] ℂ) :=
  {L | ∃ (n : ℕ) (ν : Measure (Fin n → Circle)), ν.IsHaarMeasure ∧ ν Set.univ = dt Set.univ ∧
    ∃ (ψ : (Fin n → Circle) → Distribution (rationalPoints X.G)) (w : (Fin n → Circle) → ℂ),
      Integrable w ν ∧ (∀ f, L f = ∫ s, w s * fullSourceRow C hα (ψ s) f.val ∂ν) ∧
      ∃ (m : ℕ) (σ : Fin m → (Fin n → Circle) →* (I → Circle)) (t : Fin m → I → Circle)
        (c : Fin m → (Fin n → Circle) → ℂ),
        (∀ i, Continuous (σ i)) ∧ (∀ i, Function.Surjective (σ i)) ∧ (∀ i, Continuous (c i)) ∧
        ∀ s, ψ s - ∑ i, c i s • φ (Torus.unitaryPoint (t i * σ i s)) ∈ Submodule.span ℂ outside}

section Restriction

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (A : Submodule ℂ E)
  {T Y : Type} [MeasurableSpace T] (τ : Measure T) (e : T → Y) (Φ : A →ₗ[ℂ] Y → ℂ)

private abbrev densitiesOn := densityForms τ e Φ

private theorem densitiesOn_spec {L : E →ₗ[ℂ] ℂ} (h : L.comp A.subtype ∈ densitiesOn A τ e Φ) :
    ∃ ρ, ComponentDensity A τ e Φ L ρ := by
  obtain ⟨ρ, _, h⟩ := h
  exact ⟨ρ, h⟩

private theorem densitiesOn_reindex [TopologicalSpace T] [BorelSpace T] [CompactSpace T]
    {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν] {w : S → ℂ}
    {L : A →ₗ[ℂ] ℂ} (Ψ : A →ₗ[ℂ] S → ℂ)
    (hl : ∀ f, L f = ∫ s, w s * Ψ f s ∂ν) (hw : Integrable w ν)
    (hc : ∀ f, Continuous (fun t => Φ f (e t))) {R : Type} [Fintype R]
    (σ : R → S → T) (c : R → S → ℂ) (hσ : ∀ i, MeasurePreserving (σ i) ν τ)
    (ha : ∀ i, Integrable (fun s => w s * c i s) ν)
    (he : ∀ f s, Ψ f s = ∑ i, c i s * Φ f (e (σ i s)))
    [TopologicalSpace S] [BorelSpace S] [CompactSpace S] (hΨ : ∀ f, Continuous (Ψ f)) :
    L ∈ densitiesOn A τ e Φ := by
  have hJ : FourierDensity ν id Ψ L w := by
    intro f
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hΨ f).continuousOn
    exact ⟨hw.mul_bdd (hΨ f).aestronglyMeasurable (.of_forall fun s => hB s (Set.mem_univ _)),
      hl f⟩
  exact hJ.reindex hc σ c hσ ha he

end Restriction

variable {C hα outside φ dt a} [dt.IsHaarMeasure]
  {d : I → SourceFreeHeight C} {W : Type} [Group W] [MulAction W (I → ℂˣ)]
  (hs : SourceLaurentFamily.{r} C hα outside φ d W)

include hs in
private theorem SourceLaurentFamily.piece_mem {L : sourceFreeComponent C hα a outside →ₗ[ℂ] ℂ}
    (hL : L ∈ sourceSpectralPieces C hα outside φ dt a) :
    L ∈ densitiesOn (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
      dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) := by
  obtain ⟨n, ν, hν, hmass, ψ, w, hw, hL, m, σ, t, c, hσ, hsurj, hc, hψ⟩ := hL
  let θ (i : Fin m) (s : Fin n → Circle) := t i * σ i s
  have hp (i : Fin m) : MeasurePreserving (θ i) ν dt :=
    (measurePreserving_mul_left dt (t i)).comp
      (MonoidHom.measurePreserving (hσ i) (hsurj i) hmass)
  have hi (i : Fin m) : Integrable (fun s => w s * c i s) ν := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hc i).continuousOn
    exact hw.mul_bdd (hc i).aestronglyMeasurable (.of_forall fun s => hB s (Set.mem_univ _))
  have he (f : sourceFreeComponent C hα a outside) (s : Fin n → Circle) :
      fullSourceRow C hα (ψ s) f.val = ∑ i, c i s *
        fullSourceRow C hα (φ (Torus.unitaryPoint (θ i s))) f.val := by
    have hker : Submodule.span ℂ outside ≤
        LinearMap.ker ((LinearMap.applyₗ f.val).comp (fullSourceRow C hα)) :=
      Submodule.span_le.mpr fun u hu => (mem_sourceSpectralTests C).mp f.property.2 _ ⟨u, hu, rfl⟩
    have hk := LinearMap.mem_ker.mp (hker (hψ s))
    rw [map_sub, sub_eq_zero, map_sum] at hk
    simp only [map_smul, smul_eq_mul, LinearMap.comp_apply] at hk
    exact hk
  refine densitiesOn_reindex (E := ↥C.compactTests) (sourceFreeComponent C hα a outside) dt
    Torus.unitaryPoint (sourceFreeTransform C hα a outside φ)
    (sourceFreeTransform C hα a outside ψ) hL hw
    (fun f => (hs.finite_series a f).continuous) θ c hp hi he ?_
  intro f
  change Continuous (fun s => fullSourceRow C hα (ψ s) f.val)
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hc i).mul
    ((hs.finite_series a f).continuous.comp (continuous_const.mul (hσ i)))

include hs in
theorem SourceLaurentFamily.density_of_pieces {L : C.compactTests →ₗ[ℂ] ℂ}
    (hL : L.comp (sourceFreeComponent C hα a outside).subtype ∈
      Submodule.span ℂ (sourceSpectralPieces C hα outside φ dt a)) :
    ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
      dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) L ρ := by
  apply densitiesOn_spec
  exact Submodule.span_le.mpr (fun _ hu => hs.piece_mem hu) hL

include hs in
/-- On one free height, a spectral expansion for a single unipotent basis
gives densities for every other basis at the same central representative. -/
theorem SourceLaurentFamily.density_of_basis (H : SourceHeight X)
    {meas : ∀ z : centralPoints X.G, Measures X z} {z : centralPoints X.G}
    {J J' : Type} {b : Module.Basis J ℂ (sourceOver X {1})}
    (b' : Module.Basis J' ℂ (sourceOver X {1}))
    (ho : ∀ j, (sourceOrbitForm C meas b z j).comp (sourceFreeComponent C hα a outside).subtype ∈
      Submodule.span ℂ (sourceSpectralPieces C hα outside φ dt a)) (j' : J') :
    ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
      dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ)
      (sourceOrbitForm C meas b' z j') ρ := by
  have := finite_unipotent_labels H hα b
  let := Fintype.ofFinite J
  apply hs.density_of_pieces
  have he : (sourceOrbitForm C meas b' z j').comp (sourceFreeComponent C hα a outside).subtype =
      ∑ j, (b.repr (b' j')) j •
        (sourceOrbitForm C meas b z j).comp (sourceFreeComponent C hα a outside).subtype := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, sourceOrbitForm_apply]
    conv_lhs => rw [← b.sum_repr (b' j')]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ho j)

end Langlands.Stabilization.Ordinary.Spectral
