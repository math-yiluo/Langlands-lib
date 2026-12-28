import Langlands.Stabilization.Ordinary.Spectral.MeasuredSourceTrace
import Langlands.Stabilization.Ordinary.Spectral.SourceFibreIntegral

/-! # Source height integrals as a linear map on compact central classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Local.Schwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Hecke
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Filter MeasureTheory Langlands.BaseChange Langlands.Endoscopy.Weighted
open scoped SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (hα : X.α = Iso.refl X.G) (hβ : M.α = Iso.refl M.G)
  {C : Subgroup (rationalPoints X.G)} (hc : C ≤ Subgroup.center (rationalPoints X.G))
  (hmX : ∀ c : C, CentralTranslation.Measures X (sourceCenter X (Subgroup.inclusion hc c)))

variable [CharZero F] {t : LocalTriplet X} {L : SourceLevi X M} (D : ComparisonInputs t L)
  (χ : SmoothUnitaryCharacter C) {S : Set (Regular X.α)}
  (hS : let _ := sourceSmul X hc; ∀ j, ∃ (c : C) (k : Regular X.α), k ∈ S ∧ c • k = j)

variable (ω : SmoothUnitaryCharacter (sourceLeviSubgroup L C))
  {W' : Type*} [TopologicalSpace W'] {q' : S → W'} {X' : Set W'}
  {T : Type*} [AddCommGroup T] [Module ℂ T]
  (π : Representation ℂ (rationalPoints M.G) T) (hπ : IsAdmissible π)
  (hω : ∀ (z : sourceLeviSubgroup L C) (w : T), π z.val w = (ω z : ℂ) • w)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (z : sourceQuotient M (sourceLeviSubgroup L C) →+ E) (b : HeightFibre E)

/-- Put a local representative on the distinguished factor of the split fibre. -/
abbrev sourceDefectFibre
    (φ : centralAc (ordinaryChart M.D.reductive) (sourceLeviSubgroup L C) ω.toMonoidHom) :
    SourceFibre E where
  F := F
  M := M
  Z := sourceLeviSubgroup L C
  ζ := ω.toMonoidHom
  W := T
  rep := π
  adm := hπ
  central := hω
  φ := φ
  z := z
  away := b

variable [MeasurableSpace (sourceQuotient M (sourceLeviSubgroup L C) × ↥(Function.support b.c))]
  [MeasurableSingletonClass (sourceQuotient M (sourceLeviSubgroup L C) × ↥(Function.support b.c))]
  [SFinite b.μ]

/-- The trace conclusion of `existsUnique_measuredSourceTrace` suffices to
integrate on the split fibre and obtain a unique Schwartz-valued linear map. -/
theorem existsUnique_sourceDefectProfile
    (htrace : ∃! c : tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X' →ₗ[ℂ]
        rapidSequences (sourceQuotient M (sourceLeviSubgroup L C)),
      ∀ f, (sourceDefectLifts hα hβ hc hmX D χ hS ω f.val).Nonempty ∧
        ∀ φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val, (c f).val = sourceTrace π hπ φ) :
    ∃! H : tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X' →ₗ[ℂ] 𝓢(E, ℂ),
      ∀ f, (sourceDefectLifts hα hβ hc hmX D χ hS ω f.val).Nonempty ∧
        ∀ φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val, ∀ w,
          H f w = ∫ p, (sourceDefectFibre ω π hπ hω z b φ).integrand w p ∂(Measure.count.prod b.μ) := by
  obtain ⟨c, hc', _⟩ := htrace
  let A := tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X'
  let Q := sourceQuotient M (sourceLeviSubgroup L C)
  let F₀ := sourceDefectFibre ω π hπ hω z b
  let v (f : A) (w : E) (x : Q) := (c f).val x * b.profile (w - z x)
  have hv (f : A) (w : E) : Summable (v f w) := by
    let _ := valuationLattice_discrete M
    have hs : Summable (fun i => ‖(c f).val i‖) := by
      simpa only [pow_zero, mul_one] using quotient_moments (c f).property 0
    obtain ⟨B, hB⟩ := b.regular.1.continuous.bounded_above_of_compact_support b.regular.2
    refine Summable.of_norm_bounded (hs.mul_right B) fun x => ?_
    rw [show v f w x = (c f).val x * b.profile (w - z x) from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hr (f : A) (φ) (hφ : φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val) :
      (F₀ φ).coeff ∈ rapidSequences (sourceQuotient (F₀ φ).M (F₀ φ).Z) := by
    change sourceTrace π hπ φ ∈ rapidSequences Q
    rw [← (hc' f).2 φ hφ]
    exact (c f).property
  have he (f : A) (φ) (hφ : φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val) (w : E) :
      (F₀ φ).value w = ∑' x, v f w x := by
    apply tsum_congr
    intro x
    exact congrArg (fun a => a x * b.profile (w - z x)) ((hc' f).2 φ hφ).symm
  have hs (f : A) : ∃ g : 𝓢(E, ℂ), ∀ w, g w = ∑' x, v f w x := by
    obtain ⟨φ, hφ⟩ := (hc' f).1
    obtain ⟨g, hg⟩ := (F₀ φ).schwartz (hr f φ hφ)
    exact ⟨g, fun w => (hg w).trans (he f φ hφ w)⟩
  choose g hg using hs
  let H : A →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun := g
      map_add' := by
        intro f f'
        ext w
        rw [add_apply, hg, hg, hg, ← (hv f w).tsum_add (hv f' w)]
        exact tsum_congr fun i => by simp [v, add_mul]
      map_smul' := by
        intro a f
        ext w
        rw [smul_apply, hg, hg, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by simp [v, mul_assoc] }
  have hint (f : A) (φ) (hφ : φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val) (w : E) :
      H f w = ∫ p, (F₀ φ).integrand w p ∂(Measure.count.prod b.μ) := by
    exact (hg f w).trans ((he f φ hφ w).symm.trans ((F₀ φ).integral_eq_value (hr f φ hφ) w).symm)
  refine ⟨H, fun f => ⟨(hc' f).1, hint f⟩, ?_⟩
  intro J hJ
  refine LinearMap.ext fun f => ?_
  obtain ⟨φ, hφ⟩ := (hc' f).1
  ext w
  exact ((hJ f).2 φ hφ w).trans (hint f φ hφ w).symm

end Langlands.Stabilization.Ordinary.Spectral
