import Langlands.Representation.RealReductive.VoganLieSubset

/-! # Comparing half sums by multiplicities of real gradings -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.LieWeightProjection LieAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i j
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {K : Type v} [LieRing K] [LieAlgebra ℂ K]
  {I : Type i} [Fintype I] {J : Type j} [Fintype J]
  {x : L} {y : K} {b : Basis I ℂ L} {c : Basis J ℂ K} {d : I → ℝ} {e : J → ℝ}

/-- Multiplicity of a real eigenvalue of the adjoint action. -/
def adMultiplicity (x : L) (r : ℝ) : ℕ :=
  finrank ℂ (End.eigenspace (ad ℂ L x) (r : ℂ))

theorem IsRealAdBasis.multiplicity (hb : IsRealAdBasis x b d) (r : ℝ) :
    adMultiplicity x r = (Finset.univ.filter fun i => d i = r).card := by
  classical
  let s := Finset.univ.filter fun i => d i = r
  let f : s → L := fun i => b i.val
  have he : End.eigenspace (ad ℂ L x) (r : ℂ) = Submodule.span ℂ (Set.range f) := by
    apply le_antisymm
    · intro z hz
      have hm := mem_eigenSpan_of_ad b (fun a => (d a : ℂ)) x hb (r : ℂ)
        (show ⁅x,z⁆ = (r : ℂ) • z from End.mem_eigenspace_iff.mp hz)
      apply Submodule.span_mono _ hm
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Complex.ofReal_injective hi⟩⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,End.mem_eigenspace_iff]
      change ⁅x,b i.val⁆ = (r : ℂ) • b i.val
      rw [hb,(Finset.mem_filter.mp i.prop).2]
  have hi : LinearIndependent ℂ f := b.linearIndependent.comp _ Subtype.val_injective
  rw [adMultiplicity,he,finrank_span_eq_card hi,Fintype.card_coe]

theorem IsRealAdBasis.sum_multiplicity (hb : IsRealAdBasis x b d) (s : Finset ℝ)
    (hs : ∀ i, d i ∈ s) :
    2 * halfPositiveSum d = ∑ r ∈ s, (adMultiplicity x r : ℝ) * max r 0 := by
  classical
  have hm : ∀ i ∈ Finset.univ, d i ∈ s := fun i _ => hs i
  rw [halfPositiveSum,mul_div_cancel₀ _ (two_ne_zero' ℝ),← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro r _
  rw [hb.multiplicity,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- If the multiplicity comparison fails by at most one at a single
    nonnegative degree, the difference is bounded by half that degree. -/
theorem IsRealAdBasis.half_sub_le (hb : IsRealAdBasis x b d) (hc : IsRealAdBasis y c e)
    {p : ℝ} (hp : 0 ≤ p) (hm : ∀ r : ℝ, 0 < r →
      adMultiplicity x r ≤ 2 * adMultiplicity y r + if r = p then 1 else 0) :
    halfPositiveSum d - 2 * halfPositiveSum e ≤ p / 2 := by
  classical
  let s := insert p (Finset.univ.image d ∪ Finset.univ.image e)
  have h1 := hb.sum_multiplicity s (fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem d (Finset.mem_univ i))))
  have h2 := hc.sum_multiplicity s (fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ i))))
  have h3 : ∑ r ∈ s, (adMultiplicity x r : ℝ) * max r 0 ≤
      ∑ r ∈ s, (2 * ((adMultiplicity y r : ℝ) * max r 0) + if r = p then p else 0) := by
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : 0 < r
    · have hh : (adMultiplicity x r : ℝ) ≤ 2 * (adMultiplicity y r : ℝ) +
          if r = p then 1 else 0 := by exact_mod_cast hm r hr
      have ht := mul_le_mul_of_nonneg_right hh hr.le
      rw [max_eq_left hr.le]
      split_ifs at * with he
      · subst r; linarith
      · linarith
    · rw [max_eq_right (le_of_not_gt hr),mul_zero,mul_zero,mul_zero,zero_add]
      split <;> simp [hp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_insert_self _ _)] at h3
  linarith

end Langlands.RealReductive.VoganLieResolution
