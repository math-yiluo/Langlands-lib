import Langlands.Stabilization.Ordinary.Spectral.SampledSpectrum
import Langlands.Stabilization.Ordinary.Spectral.CentralSlices

/-! # Central translates of orbital forms on one parabolic height slice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open MeasureTheory
open scoped Classical
open Langlands.Stabilization.Local Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions

variable {C : Type*} [Group C] [TopologicalSpace C] {B Λ : Type*}
  [AddCommGroup B] [AddCommGroup Λ] [IsAddTorsionFree Λ]

/-- A second locally constant height in a torsion-free group kills the
compact kernel of the first height. -/
theorem zero_on_compact_height_kernel (D : HeightChart C B) (L : HeightChart C Λ)
    (hc : IsCompact (D.kernel : Set C)) (k : C) (hk : k ∈ D.kernel) :
    L.linear (Additive.ofMul k) = 0 := by
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => L.origin + n • L.linear (Additive.ofMul k)) := by
    intro m n h
    have he := add_left_cancel h
    rcases le_total m n with hmn | hnm
    · have h0 : (n - m) • L.linear (Additive.ofMul k) = 0 := by
        rw [sub_nsmul _ hmn, he, add_neg_cancel]
      exact le_antisymm hmn (Nat.sub_eq_zero_iff_le.mp ((nsmul_eq_zero_iff_left hn).mp h0))
    · have h0 : (m - n) • L.linear (Additive.ofMul k) = 0 := by
        rw [sub_nsmul _ hnm, he, add_neg_cancel]
      exact le_antisymm (Nat.sub_eq_zero_iff_le.mp ((nsmul_eq_zero_iff_left hn).mp h0)) hnm
  refine Set.infinite_range_of_injective hi ((finite_height_image L hc).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨k ^ n, D.kernel.pow_mem hk n, ?_⟩
  rw [HeightChart.height, ofMul_pow, map_nsmul]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {R : Type*} {X T : Type}
  [MeasurableSpace T] {A : Submodule ℂ E} {μ : Measure T} {e : T → X}
  {φ : A →ₗ[ℂ] X → ℂ} {D : HeightChart C B} {L : HeightChart C Λ} {Z : Subgroup C}
  {q : B ⧸ centralPeriods D Z} {orb : C → R → E →ₗ[ℂ] ℂ}

/-- The first height records support modulo central periods. The second
records the unramified part of the central action on the transform. -/
structure CentralOrbitSlice (D : HeightChart C B) (L : HeightChart C Λ) (Z : Subgroup C)
    (q : B ⧸ centralPeriods D Z) (orb : C → R → E →ₗ[ℂ] ℂ) (μ : Measure T) (e : T → X)
    (φ : A →ₗ[ℂ] X → ℂ) : Prop where
  compact : IsCompact (D.kernel : Set C)
  support : ∀ z, QuotientAddGroup.mk' (centralPeriods D Z) (D.height z) ≠ q →
    ∀ r (f : A), orb z r f = 0
  period : ∀ u : Z, ∃ c : ℂ, ∀ z r (f : A), orb (u.val * z) r f = c * orb z r f
  translate : ∃ (ω : C → ℂ) (τ : T → Λ → ℂ), (∀ t, τ t 0 = 1) ∧
    ∀ k ∈ D.kernel, ∀ f : A, ∃ g : A, (∀ z r, orb (k * z) r f = orb z r g) ∧
      ∀ t, φ g (e t) = ω k * τ t (L.linear (Additive.ofMul k)) * φ f (e t)
  density : ∀ z r, ∃ ρ, FourierDensity μ e φ ((orb z r).comp A.subtype) ρ

namespace CentralOrbitSlice

variable (h : CentralOrbitSlice D L Z q orb μ e φ)

include h in
theorem compact_translate (k : C) (hk : k ∈ D.kernel) :
    ∃ c : ℂ, ∀ z r (f : A), orb (k * z) r f = c * orb z r f := by
  obtain ⟨ω, τ, hτ, ha⟩ := h.translate
  refine ⟨ω k, fun z r f => ?_⟩
  obtain ⟨g, hg, hφ⟩ := ha k hk f
  obtain ⟨ρ, hρ⟩ := h.density z r
  rw [hg]
  change ((orb z r).comp A.subtype) g = ω k * ((orb z r).comp A.subtype) f
  rw [(hρ g).2, (hρ f).2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change ρ t * φ g (e t) = ω k * (ρ t * φ f (e t))
  rw [hφ, zero_on_compact_height_kernel D L h.compact k hk, hτ, mul_one, mul_left_comm]

include h in
/-- If the fibre is empty, every central translate vanishes. Otherwise a
single representative suffices for all unipotent labels simultaneously. -/
theorem exists_representative :
    ∃ z₀ : C, ∀ z : C, ∃ c : ℂ, ∀ r (f : A), orb z r f = c * orb z₀ r f := by
  by_cases he : ∃ z, QuotientAddGroup.mk' (centralPeriods D Z) (D.height z) = q
  · obtain ⟨z₀, h₀⟩ := he
    refine ⟨z₀, fun z => ?_⟩
    by_cases hz : QuotientAddGroup.mk' (centralPeriods D Z) (D.height z) = q
    · obtain ⟨u, hu⟩ := (isHeightProjection_mk D Z _ _).mp (h₀.trans hz.symm)
      have hd : D.height (u.val * z₀) = D.height z := (height_mul_left D _ _).trans hu
      have hl := add_left_cancel (show D.origin + D.linear (Additive.ofMul (u.val * z₀)) =
        D.origin + D.linear (Additive.ofMul z) from hd)
      let k := z * (u.val * z₀)⁻¹
      have hk : k ∈ D.kernel := by
        change D.linear (Additive.ofMul (z * (u.val * z₀)⁻¹)) = 0
        rw [ofMul_mul, ofMul_inv, map_add, map_neg, hl, add_neg_cancel]
      obtain ⟨a, ha⟩ := h.compact_translate k hk
      obtain ⟨b, hb⟩ := h.period u
      refine ⟨a * b, fun r f => ?_⟩
      have ht := ha (u.val * z₀) r f
      rw [show k * (u.val * z₀) = z by exact inv_mul_cancel_right _ _, hb, ← mul_assoc] at ht
      exact ht
    · exact ⟨0, fun r f => (h.support z hz r f).trans (zero_mul _).symm⟩
  · exact ⟨1, fun z => ⟨0, fun r f => (h.support z (fun hz => he ⟨z, hz⟩) r f).trans
      (zero_mul _).symm⟩⟩

include h in
theorem kernel_eq : ∃ z : C, ∀ f : A,
    (f : E) ∈ localDoubleZero orb ↔ ∀ r, orb z r f = 0 := by
  obtain ⟨z, hz⟩ := h.exists_representative
  refine ⟨z, fun f => ⟨fun hf => mem_localDoubleZero.mp hf z, fun hf => ?_⟩⟩
  refine mem_localDoubleZero.mpr fun y r => ?_
  obtain ⟨c, hc⟩ := hz y
  rw [hc r f, hf, mul_zero]

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [PreconnectedSpace T] [BorelSpace T] [μ.IsHaarMeasure] [μ.InnerRegular]

include h in
/-- The local orbital hypothesis for the sampled spectral expansion, using
only finiteness of the unipotent labels. -/
theorem orbitalSpectrum [Finite R] {W : Type} [Group W] [Fintype W] [MulAction W X]
    (χ : X → ℂ) (P : Subalgebra ℂ (X → ℂ)) (ha : Torus.AffineCharacters W χ e)
    (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ P)
    (hi : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ P)
    (hm : ∀ f, ∀ p ∈ P, (∀ (w : W) x, p (w • x) = p x) → ∃ g, φ g = φ f * p) :
    OrbitalSpectrum (localDoubleZero orb) A φ := by
  let := Fintype.ofFinite R
  let b := (Fintype.equivFin R).symm
  obtain ⟨z, hz⟩ := h.kernel_eq
  choose ρ hρ using h.density z
  refine ⟨T, W, Fin (Fintype.card R), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, μ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => (orb z (b i)).comp A.subtype, e, fun i => ρ (b i), χ, P, ?_,
    fun i => hρ (b i), ha, hχ, hi, hm⟩
  intro f hf
  refine (hz f).mpr fun r => ?_
  obtain ⟨i, rfl⟩ := b.surjective r
  exact hf i

end CentralOrbitSlice
end Langlands.Stabilization.Ordinary.Spectral
