import Langlands.Representation.RealReductive.CayleyOnePairRealization
import Langlands.Representation.RealReductive.CompactCartanRhoPairing
import Langlands.Representation.RealReductive.EllipticCartanSimpleRootPhases

/-! # Shifting a dominant singular parameter along a chosen simple wall -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {β lam : t →ₗ[ℝ] ℂ}

open private sum_roots_apply_eq_zero_of_ad_invariant from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private root_ne_double_of_isRoot from Langlands.Representation.RealReductive.CompactCartanRhoPairing
open private rootPairing_nonpos_of_distinct_simple from
  Langlands.Representation.RealReductive.EllipticCartanSimpleRootPhases

/-- The sum of all positive roots except the chosen simple root. -/
def simpleWallShift (Δ : Set (t →ₗ[ℝ] ℂ)) (β : t →ₗ[ℝ] ℂ) : t →ₗ[ℝ] ℂ :=
  2 • rho Δ - β

variable (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β)
include ht hΔ hs

theorem simpleWallShift_eq_sum :
    simpleWallShift Δ β = ∑ γ ∈ (R.positiveRootsFinset ht hΔ).erase β, γ := by
  rw [simpleWallShift, ← R.sum_positiveRootsFinset_eq_two_rho ht hΔ]
  have h := Finset.sum_erase_add _ (fun γ => γ) ((R.mem_positiveRootsFinset ht hΔ).mpr hs.1)
  exact sub_eq_iff_eq_add.mpr h.symm

theorem isAnalyticallyIntegral_simpleWallShift : R.IsAnalyticallyIntegral t (simpleWallShift Δ β) :=
  (R.analyticallyIntegralForms t).sub_mem (R.isAnalyticallyIntegral_two_rho ht hΔ)
    (R.isAnalyticallyIntegral_of_isRoot ht (IsPositiveSystem.isRoot R t hΔ hs.1))

/-- The sum of the other positive roots kills the coroot vector of the chosen root. -/
theorem simpleWallShift_apply_corootVector : simpleWallShift Δ β (R.corootVector t β) = 0 := by
  have hb := IsPositiveSystem.isRoot R t hΔ hs.1
  let S := (R.positiveRootsFinset ht hΔ).erase β
  have hm (γ : t →ₗ[ℝ] ℂ) : γ ∈ S ↔ γ ≠ β ∧ γ ∈ Δ := by simp [S]
  have hr (γ) (h : γ ∈ S) := IsPositiveSystem.isRoot R t hΔ ((hm _).mp h).2
  rw [simpleWallShift_eq_sum ht hΔ hs,LinearMap.sum_apply]
  refine sum_roots_apply_eq_zero_of_ad_invariant R ht hb S hr ?_ ?_
  · intro γ hγ hne
    refine (hm _).mpr ⟨fun he => (hr γ hγ).1 (add_left_cancel (he.trans (add_zero β).symm)), ?_⟩
    obtain ⟨X,_,hX⟩ := hΔ
    have hp : 0 < ((β + γ) X).im := by
      rw [LinearMap.add_apply,Complex.add_im]
      exact add_pos (show β ∈ R.positiveRootsOf t X from hX ▸ hs.1).2
        (show γ ∈ R.positiveRootsOf t X from hX ▸ ((hm _).mp hγ).2).2
    rw [hX]
    exact ⟨⟨fun he => by simp [he] at hp,hne⟩,hp⟩
  · intro γ hγ hne
    have hroot : R.IsRoot t (-β + γ) := ⟨fun h => ((hm _).mp hγ).1 (neg_add_eq_zero.mp h).symm,hne⟩
    refine (hm _).mpr ⟨?_,?_⟩
    · intro he
      apply root_ne_double_of_isRoot R ht hb (hr γ hγ)
      rw [two_smul]
      exact (neg_add_eq_iff_eq_add.mp he)
    · rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hroot with h|h
      · exact h
      · exact (hs.2 γ ((hm _).mp hγ).2 _ h (by abel)).elim

theorem rootPairing_simpleWallShift_self : R.rootPairing t (simpleWallShift Δ β) β = 0 := by
  rw [rootPairing, simpleWallShift_apply_corootVector ht hΔ hs, Complex.zero_im]

/-- Every positive root except the chosen one pairs strictly positively with the shift. -/
theorem rootPairing_simpleWallShift_pos (hI : R.IsInnerType) {γ : t →ₗ[ℝ] ℂ}
    (hγ : γ ∈ Δ) (hne : γ ≠ β) : 0 < R.rootPairing t (simpleWallShift Δ β) γ := by
  let μ := simpleWallShift Δ β
  let bad := (R.positiveRootsFinset ht hΔ).filter fun α => α ≠ β ∧ ¬0 < R.rootPairing t μ α
  have hb (α : t →ₗ[ℝ] ℂ) : α ∈ bad ↔ α ∈ Δ ∧ α ≠ β ∧ ¬0 < R.rootPairing t μ α := by
    simp only [bad,Finset.mem_filter,R.mem_positiveRootsFinset]
  obtain ⟨X,hreg,hX⟩ := hΔ
  by_contra h
  obtain ⟨α,ha,hmin⟩ := Finset.exists_min_image bad (fun α => (α X).im) ⟨γ,(hb _).mpr ⟨hγ,hne,h⟩⟩
  obtain ⟨haΔ,han,hanp⟩ := (hb α).mp ha
  have hpos (δ : t →ₗ[ℝ] ℂ) (hδ : δ ∈ Δ) : 0 < (δ X).im :=
    (show δ ∈ R.positiveRootsOf t X from hX ▸ hδ).2
  have hsys : R.IsPositiveSystem t Δ := ⟨X,hreg,hX⟩
  by_cases hsa : IsSimpleRoot Δ α
  · have hnp := rootPairing_nonpos_of_distinct_simple R hI ht.isEllipticCartan hreg
      (α := α) (β := β) (hX ▸ hsa) (hX ▸ hs) (Ne.symm han)
    apply hanp
    exact sub_pos.mpr (lt_of_le_of_lt hnp (R.isStrictlyDominant_two_rho ht hsys α haΔ))
  obtain ⟨δ,hδ,ε,hε,he⟩ : ∃ δ ∈ Δ, ∃ ε ∈ Δ, α = δ + ε := by
    by_contra! hf
    exact hsa ⟨haΔ,hf⟩
  have hsmall (ζ : t →ₗ[ℝ] ℂ) (hζ : ζ ∈ Δ) (hlt : (ζ X).im < (α X).im) :
      ζ = β ∧ R.rootPairing t μ ζ = 0 ∨ 0 < R.rootPairing t μ ζ := by
    by_cases heq : ζ = β
    · exact Or.inl ⟨heq,heq.symm ▸ rootPairing_simpleWallShift_self ht hsys hs⟩
    exact Or.inr (by_contra fun hz => hlt.not_ge (hmin ζ ((hb ζ).mpr ⟨hζ,heq,hz⟩)))
  have hd := hsmall δ hδ (by rw [he,LinearMap.add_apply,Complex.add_im]; exact lt_add_of_pos_right _ (hpos ε hε))
  have he' := hsmall ε hε (by rw [he,LinearMap.add_apply,Complex.add_im]; exact lt_add_of_pos_left _ (hpos δ hδ))
  have hsum : R.rootPairing t μ α = R.rootPairing t μ δ + R.rootPairing t μ ε := by
    rw [he]
    simp only [R.rootPairing_eq_im_apply_corootVector t ht.1,LinearMap.add_apply,Complex.add_im]
  rcases hd with ⟨hd,hz⟩|hd <;> rcases he' with ⟨he',hw⟩|he'
  · apply root_ne_double_of_isRoot R ht (IsPositiveSystem.isRoot R t hsys hs.1)
      (IsPositiveSystem.isRoot R t hsys haΔ)
    rw [he,hd,he',two_smul]
  all_goals linarith

theorem isDominant_simpleWallShift (hI : R.IsInnerType) :
    R.IsDominant t Δ (simpleWallShift Δ β) := by
  intro γ hγ
  by_cases he : γ = β
  · rw [he,rootPairing_simpleWallShift_self ht hΔ hs]
  exact (rootPairing_simpleWallShift_pos ht hΔ hs hI hγ he).le

/-- Moving along the wall gives a one-pair parameter, with strict signs prescribed by
the original chamber even if the unshifted parameter was on several walls. -/
theorem simpleWallShift_onePair (hI : R.IsInnerType) (hd : R.IsDominant t Δ lam)
    (hz : R.rootPairing t lam β = 0) (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) :
    let ν := lam + simpleWallShift Δ β
    R.IsHarishChandraParameter t ν ∧ R.rootPairing t ν β = 0 ∧
      R.IsSingularOnlyAt ν β ∧
      strictParameterRoots ht ν = (R.positiveRootsFinset ht hΔ).erase β := by
  let ν := lam + simpleWallShift Δ β
  have hadd (γ) : R.rootPairing t ν γ =
      R.rootPairing t lam γ + R.rootPairing t (simpleWallShift Δ β) γ := by
    simp only [ν, rootPairing, LinearMap.add_apply, Complex.add_im]
  have hneg (γ) : R.rootPairing t ν (-γ) = - R.rootPairing t ν γ := by
    simp [R.rootPairing_eq_im_apply_corootVector t ht.1]
  have hdom : R.IsDominant t Δ ν := by
    intro γ hγ
    rw [hadd]
    exact add_nonneg (hd γ hγ) (isDominant_simpleWallShift ht hΔ hs hI γ hγ)
  have hb : R.rootPairing t ν β = 0 := by
    rw [hadd, hz, rootPairing_simpleWallShift_self ht hΔ hs, add_zero]
  have hpos (γ) (hγ : γ ∈ Δ) (hne : γ ≠ β) : 0 < R.rootPairing t ν γ := by
    rw [hadd]
    exact add_pos_of_nonneg_of_pos (hd γ hγ) (rootPairing_simpleWallShift_pos ht hΔ hs hI hγ hne)
  refine ⟨⟨Δ, hΔ, hdom, ?_⟩, hb, ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact (R.analyticallyIntegralForms t).add_mem hi (isAnalyticallyIntegral_simpleWallShift ht hΔ hs)
  · intro γ hγ hzero
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hγ with h|h
    · exact Or.inl (by_contra fun he => hzero.not_gt (hpos γ h he))
    · right
      apply neg_eq_iff_eq_neg.mp
      by_contra he
      exact (hpos (-γ) h he).ne' (by rw [hneg, hzero, neg_zero])
  · ext γ
    rw [mem_strictParameterRoots ht, Finset.mem_erase, R.mem_positiveRootsFinset]
    constructor
    · rintro ⟨hγ, hp⟩
      refine ⟨fun he => hb.not_gt (he ▸ hp), ?_⟩
      rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hγ with h|h
      · exact h
      have hn := hdom _ h
      rw [hneg] at hn
      exact False.elim (hp.not_ge (neg_nonneg.mp hn))
    · rintro ⟨hne,hγ⟩
      exact ⟨IsPositiveSystem.isRoot R t hΔ hγ, hpos γ hγ hne⟩

/-- Both neighboring limits at the shifted parameter, in the original chamber
and the chamber obtained by reversing the chosen noncompact simple root. -/
theorem exists_adjacent_limits_simpleWallShift [ConnectedSpace G]
    (hd : R.IsDominant t Δ lam) (hz : R.rootPairing t lam β = 0)
    (hi : R.IsAnalyticallyIntegral t (lam - rho Δ)) (hn : ¬R.IsCompactRoot t β) :
    let ν := lam + simpleWallShift Δ β
    ∃ δ₁ δ₂ : HilbertRepresentation.{v,w} G, δ₁.IsUnitary ∧ δ₂.IsUnitary ∧
      R.IsLimitOfDiscreteSeries t ν Δ δ₁ ∧
      R.IsLimitOfDiscreteSeries t ν (insert (-β) (Δ \ {β})) δ₂ := by
  obtain ⟨hl, hz', hp, he⟩ :=
    simpleWallShift_onePair ht hΔ hs R.isInnerType_of_connectedSpace hd hz hi
  have h := hp.exists_adjacent_limits.{u,v,w} ht hl (IsPositiveSystem.isRoot R t hΔ hs.1) hn hz'
  rw [he] at h
  have hβ : β ∈ R.positiveRootsFinset ht hΔ := (R.mem_positiveRootsFinset ht hΔ).mpr hs.1
  have hset : (R.positiveRootsFinset ht hΔ : Set _) = Δ := by ext; simp
  have hc := h.2.2
  rw [Finset.insert_erase hβ, hset, Finset.coe_insert, Finset.coe_erase, hset] at hc
  exact hc

end Langlands.RealReductive.RealReductiveGroup
