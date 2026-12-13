import Langlands.Representation.RealReductive.ZeroLeviFaceExpansion
import Langlands.Representation.RealReductive.ChamberExpansionExponentComparison
import Langlands.Representation.RealReductive.CoefficientLeadingExponents

/-! # Exact regrouping and leading exponents of standard face expansions -/

noncomputable section

open Set Filter
open scoped Classical Topology

namespace Langlands.RealReductive

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

local notation "K" => R.maximalCompact × R.maximalCompact

namespace CoefficientExpansion

/-- Retain just the polynomials indexed by the chosen set of exponents. -/
def subexpansion {X : Type x} (E : CoefficientExpansion P X) (s : Set P.ComplexDual) :
    CoefficientExpansion P X where
  polynomial ν a := if ν ∈ s then E.polynomial ν a else 0
  degreeBound := E.degreeBound
  totalDegree_le ν a := by
    split
    · exact E.totalDegree_le ν a
    · simp

private theorem not_mem_exponents_of_zero (E : CoefficientExpansion P K)
    (hE : E.IsChamberExpansion 0) (hlead : E.HasFiniteLeadingExponents)
    (ν : P.ComplexDual) : ν ∉ E.exponents := by
  intro hν
  rcases subsingleton_or_nontrivial P.splitPart with hs | hn
  · obtain ⟨k, H, he⟩ := hν
    have hH : H ∈ P.openPositiveChamber := by
      rw [Subsingleton.elim H P.regularElement]
      exact fun _ hα => hα.2
    have hone : HasSum (fun μ => E.term μ k H) (E.term ν k H) := by
      apply hasSum_single ν
      intro μ hm
      exfalso
      apply hm
      apply DFunLike.ext
      intro X
      rw [Subsingleton.elim X 0, map_zero, map_zero]
    exact mul_ne_zero he (Complex.exp_ne_zero _) (hone.unique (hE H hH k).2)
  obtain ⟨μ, hμ, _⟩ := hlead.2 ν hν
  obtain ⟨H, hH, hn⟩ : ∃ H ∈ P.closedPositiveChamber, H ≠ 0 := by
    by_cases h : P.regularElement = 0
    · obtain ⟨H, hH⟩ := exists_ne (0 : P.splitPart)
      refine ⟨H, fun α hα => ?_, hH⟩
      have hp : 0 < α P.regularElement := hα.2
      rw [h, map_zero] at hp
      exact (lt_irrefl _ hp).elim
    · exact ⟨P.regularElement, fun _ hα => hα.2.le, h⟩
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  have hu := E.leadingExponents_le_of_affineRay_tendsto_zero hE hlead
    (((μ H).re - 1) • ℓ) (by
      intro T X hX k m hm
      simp only [Pi.zero_apply, mul_zero]
      exact tendsto_const_nhds) μ hμ H hH
  rw [LinearMap.smul_apply, hℓ, smul_eq_mul, mul_one] at hu
  linarith

/-- An identically vanishing subseries cannot contain an exponent of a chamber
expansion with finite leading exponents. -/
theorem not_mem_exponents_of_hasSum_zero {f : G → ℂ} (E : CoefficientExpansion P K)
    (hE : E.IsChamberExpansion f) (hlead : E.HasFiniteLeadingExponents)
    (s : Set P.ComplexDual) (hz : ∀ H ∈ P.openPositiveChamber, ∀ k : K,
      HasSum (fun ν : s => E.term ν.val k H) 0) (ν : P.ComplexDual) (hν : ν ∈ s) :
    ν ∉ E.exponents := by
  let F := E.subexpansion s
  have hc (μ : P.ComplexDual) (k : K) (H : P.splitPart) :
      F.coefficient μ k H = if μ ∈ s then E.coefficient μ k H else 0 := by
    by_cases h : μ ∈ s <;> simp [F, subexpansion, coefficient, h]
  have ht (μ : P.ComplexDual) (k : K) (H : P.splitPart) :
      F.term μ k H = if μ ∈ s then E.term μ k H else 0 := by
    by_cases h : μ ∈ s <;> simp [term, hc, h]
  have hF : F.IsChamberExpansion 0 := by
    intro H hH k
    constructor
    · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hE H hH k).1
      intro μ
      rw [ht]
      split <;> simp
    · have hs : Function.support (fun μ => F.term μ k H) ⊆ s := by
        intro μ hm
        by_contra hn
        exact hm (by simp only [ht, hn, ite_false])
      apply (hasSum_subtype_iff_of_support_subset hs).mp
      simpa only [Function.comp_def, ht, Subtype.coe_prop, ite_true, Pi.zero_apply] using hz H hH k
  have hf : F.HasFiniteLeadingExponents := by
    apply F.hasFiniteLeadingExponents_of_rootShifts P E.leadingExponents hlead.1
    rintro μ ⟨k, H, hn⟩
    apply hlead.2 μ
    refine ⟨k, H, fun he => hn ?_⟩
    simp [hc, he]
  rintro ⟨k, H, hn⟩
  exact F.not_mem_exponents_of_zero hF hf ν ⟨k, H, by simpa only [hc, hν, ite_true] using hn⟩

end CoefficientExpansion

namespace ParabolicPair.StandardFace

variable (h : P₀.StandardFace P)

private theorem restrictRoot_mem_closure {α : Module.Dual ℝ P₀.splitPart}
    (ha : α ∈ AddSubmonoid.closure P₀.positiveRoots) :
    h.restrictRoot α ∈ AddSubmonoid.closure P.positiveRoots := by
  induction ha using AddSubmonoid.closure_induction with
  | mem β hβ =>
    rcases h.restrictRoot_eq_zero_or_mem_positiveRoots hβ with hz | hp
    · rw [hz]; exact zero_mem _
    · exact AddSubmonoid.subset_closure hp
  | zero => exact (AddSubmonoid.closure P.positiveRoots).zero_mem
  | add β γ _ _ hβ hγ => exact (AddSubmonoid.closure P.positiveRoots).add_mem hβ hγ

theorem hasFiniteLeadingExponents_of_subset_image {X : Type x}
    {E₀ : CoefficientExpansion P₀ K} (hlead : E₀.HasFiniteLeadingExponents)
    {E : CoefficientExpansion P X} (hs : E.exponents ⊆ h.restrictExponent '' E₀.exponents) :
    E.HasFiniteLeadingExponents := by
  apply E.hasFiniteLeadingExponents_of_rootShifts P _ (hlead.1.image h.restrictExponent)
  intro μ hμ
  obtain ⟨ν, hν, rfl⟩ := hs hμ
  obtain ⟨ξ, hξ, α, hα, rfl⟩ := hlead.2 ν hν
  exact ⟨_, ⟨ξ, hξ, rfl⟩, h.restrictRoot α, h.restrictRoot_mem_closure hα, rfl⟩

/-- Each standard face has a normalized expansion with finite leading exponents
and exactly the restriction fibers of the given chamber expansion. -/
theorem exists_standardFaceCoefficientExpansion (hmin : P₀.IsMinimal) {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P₀ K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents) :
    ∃ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
      E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.IsRegrouping h E₀ := by
  obtain ⟨E, hE, hs, hf⟩ := h.exists_zeroLeviFaceExpansion hmin hR hz hK hE₀ hlead
  refine ⟨E, hE, h.hasFiniteLeadingExponents_of_subset_image hlead hs,
    Set.Subset.antisymm hs ?_, fun H T _ ht => hf H T ht⟩
  rintro μ ⟨ν, hν, he⟩
  by_contra hn
  apply E₀.not_mem_exponents_of_hasSum_zero hE₀ hlead {ξ | h.restrictExponent ξ = μ} _ ν he hν
  intro X hx k
  let H : P.splitPart := ⟨P.splitProj (X : 𝔸), P.splitProj_mem _⟩
  let T := X - h.inclusion H
  have heq : h.inclusion H + T = X := add_sub_cancel _ _
  have ht : P.splitProj (T : 𝔸) = 0 := by
    change P.splitProj ((X : 𝔸) - (H : 𝔸)) = 0
    rw [map_sub, P.splitProj_of_mem H.property]
    exact sub_self _
  obtain ⟨m, hm⟩ := h.exists_zeroLevi_of_splitProj_eq_zero hmin T ht
  have hz' : E.coefficient μ (k.1, m, k.2) H = 0 := by
    by_contra hc
    exact hn ⟨_, H, hc⟩
  have hsum := hf H T (by rwa [heq]) k.1 k.2 m hm μ
  rw [heq, CoefficientExpansion.term, hz', zero_mul] at hsum
  exact hsum

end ParabolicPair.StandardFace
end Langlands.RealReductive
