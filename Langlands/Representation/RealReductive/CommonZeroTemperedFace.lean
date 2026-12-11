import Langlands.Representation.RealReductive.ChamberPointParabolic
import Langlands.Representation.RealReductive.FaceRayDirection

/-! # A common maximal zero face for a family of exponents -/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

/-- A set of exponents nonpositive on the closed chamber has a common
maximal zero face. Every exponent neutral there is strictly negative in
directions that leave that face through the chamber. -/
def CommonZeroTemperedFaceStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) (B : Set P₀.ComplexDual), B.Nonempty →
    (∀ ν ∈ B, ∀ H ∈ P₀.closedPositiveChamber, (ν H).re ≤ 0) →
    ∃ H₀ : P₀.splitPart,
      let P := P₀.chamberPointParabolic hmin H₀
      ∃ h : P₀.StandardFace P,
        (∀ ν ∈ B, (ν H₀).re = 0 →
          ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α T) →
            (∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α T) → (ν T).re < 0) ∧
        (∀ ν ∈ B, ∀ H ∈ P.openPositiveChamber, (h.restrictExponent ν H).re ≤ 0) ∧
        ∃ μ ∈ B, ∀ H : P.splitPart, (h.restrictExponent μ H).re = 0

set_option maxHeartbeats 600000 in
theorem exists_commonZeroTemperedFace : CommonZeroTemperedFaceStatement P₀ := by
  classical
  intro hmin B hB hnonpos
  let roots := P₀.positiveRoots_finite.toFinset
  let active (H : P₀.splitPart) := roots.filter (fun α => 0 < α H)
  let points : Set P₀.splitPart :=
    {H | H ∈ P₀.closedPositiveChamber ∧ ∃ ν ∈ B, (ν H).re = 0}
  have hpts : points.Nonempty := by
    obtain ⟨ν, hν⟩ := hB
    refine ⟨0, fun α _ => by simp, ν, hν, ?_⟩
    simp
  let counts := (fun H => (active H).card) '' points
  have hbounded : BddAbove counts :=
    ⟨roots.card, fun _ ⟨H, _, hH⟩ => hH ▸ Finset.card_filter_le _ _⟩
  obtain ⟨H₀, h₀, hmax⟩ := Nat.sSup_mem (hpts.image fun H => (active H).card) hbounded
  obtain ⟨hclosed, μ, hμ, hμ₀⟩ := h₀
  let P := P₀.chamberPointParabolic hmin H₀
  let h : P₀.StandardFace P := ⟨P₀.chamberPointParabolic_splitPart_le hmin H₀, hclosed⟩
  have hbound (ν : P₀.ComplexDual) (hν : ν ∈ B) (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) :
      (h.restrictExponent ν H).re ≤ 0 :=
    hnonpos ν hν (h.inclusion H) (chamberPointParabolic_open_to_closed P₀ hmin H₀ hclosed H hH)
  refine ⟨H₀, h, ?_, hbound, μ, hμ, ?_⟩
  · intro ν hν hν₀ T hT hnew
    obtain ⟨β, hβ, hzβ, hpβ⟩ := hnew
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0,
        ∀ α ∈ P₀.positiveRoots, 0 < α H₀ → 0 < α H₀ + t * α T := by
      refine P₀.positiveRoots_finite.eventually_all.mpr fun α _ => ?_
      by_cases hpos : 0 < α H₀
      · have hc : Continuous fun t : ℝ => α H₀ + t * α T :=
          continuous_const.add (continuous_id.mul_const _)
        have hinit : α H₀ + 0 * α T ∈ Set.Ioi (0 : ℝ) := by simpa using hpos
        exact (hc.continuousAt.eventually (isOpen_Ioi.eventually_mem hinit)).mono fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h' => (hpos h').elim
    obtain ⟨t, ht, htpos⟩ :=
      ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    let U := H₀ + t • T
    have hu : U ∈ P₀.closedPositiveChamber := by
      intro α hα
      change 0 ≤ α (H₀ + t • T)
      rw [map_add, map_smul, smul_eq_mul]
      rcases (hclosed α hα).eq_or_lt with hz | hp
      · rw [← hz, zero_add]
        exact mul_nonneg htpos.le (hT α hα hz.symm)
      · exact (ht α hα hp).le
    have hval : (ν U).re = t * (ν T).re := by
      simp [U, map_add, map_smul, Complex.add_re, hν₀, Complex.real_smul, Complex.mul_re]
    have hle : (ν T).re ≤ 0 := nonpos_of_mul_nonpos_right
      (hval ▸ hnonpos ν hν U hu) htpos
    refine lt_of_le_of_ne hle fun hz => ?_
    have hp : U ∈ points := ⟨hu, ν, hν, by simp only [hval, hz, mul_zero]⟩
    have hsub : active H₀ ⊆ active U := by
      intro α hα
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      simpa only [U, map_add, map_smul, smul_eq_mul] using ht α
        (P₀.positiveRoots_finite.mem_toFinset.mp hr) hp
    have huβ : β ∈ active U := by
      refine Finset.mem_filter.mpr ⟨P₀.positiveRoots_finite.mem_toFinset.mpr hβ, ?_⟩
      simpa only [U, map_add, map_smul, smul_eq_mul, hzβ, zero_add] using mul_pos htpos hpβ
    have hcard : (active U).card ≤ (active H₀).card := by
      rw [show (active H₀).card = sSup counts from hmax]
      exact le_csSup hbounded (Set.mem_image_of_mem _ hp)
    have h₀β : β ∈ active H₀ := (Finset.eq_of_subset_of_card_le hsub hcard).symm ▸ huβ
    exact (ne_of_gt (Finset.mem_filter.mp h₀β).2) hzβ
  · apply P.realPart_eq_zero_of_mem_openPositiveChamber (hbound μ hμ)
      (H := P.regularElement) (fun _ hα => hα.2)
    exact hμ₀

end Langlands.RealReductive.ParabolicPair
