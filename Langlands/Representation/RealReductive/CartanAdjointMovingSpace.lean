import Langlands.LinearAlgebra.SubmoduleFinrank
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem finrank_range_baseChange_complex {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) :
    Module.finrank ℂ (LinearMap.range (f.baseChange ℂ)) = Module.finrank ℝ (LinearMap.range f) := by
  have hi : Function.Injective (f.range.subtype.baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hs : Function.Surjective (f.rangeRestrict.baseChange ℂ) :=
    LinearMap.baseChange_surjective _ (by rintro ⟨_, v, rfl⟩; exact ⟨v, rfl⟩)
  have e : f.baseChange ℂ = (f.range.subtype.baseChange ℂ).comp (f.rangeRestrict.baseChange ℂ) := by
    rw [← LinearMap.baseChange_comp]
    rfl
  rw [e, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange]

private theorem finrank_adjoint_sub_id (ht : R.IsCompactCartan 𝔱) (X : 𝔱)
    (s : Finset (𝔱 →ₗ[ℝ] ℂ))
    (hs : ∀ α, α ∈ s ↔ R.IsRoot 𝔱 α ∧ Complex.exp (α X) ≠ 1) :
    Module.finrank ℝ (LinearMap.range ((R.adjoint (R.exp X)).toLinearMap - LinearMap.id)) =
      s.card := by
  classical
  let D := (R.complexAdjoint (R.exp X)).toLinearMap - LinearMap.id
  have hD (α : 𝔱 →ₗ[ℝ] ℂ) (z : R.complexLieAlgebra) (hz : z ∈ R.cartanRootSpace 𝔱 α) :
      D z = (Complex.exp (α X) - 1) • z := by
    change R.complexAdjoint (R.exp X) z - z = _
    rw [complexAdjoint_exp_eq_weight_smul X hz, sub_smul, one_smul]
  have he : LinearMap.range D = ⨆ α ∈ s, R.cartanRootSpace 𝔱 α := by
    apply le_antisymm
    · rw [← Submodule.map_top, ← R.iSup_cartanRootSpace_eq_top ht.1, Submodule.map_iSup]
      refine iSup_le fun α => ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hD α z hz]
      by_cases h : Complex.exp (α X) = 1
      · simp [h]
      by_cases hzero : z = 0
      · simp [hzero]
      have hr : R.IsRoot 𝔱 α := ⟨fun he => h (by simp [he]),
        fun he => hzero (show z ∈ (⊥ : Submodule ℂ R.complexLieAlgebra) from he ▸ hz)⟩
      exact Submodule.smul_mem _ _ ((le_biSup (fun β => R.cartanRootSpace 𝔱 β)
        ((hs α).mpr ⟨hr, h⟩)) hz)
    · refine iSup₂_le fun α hα z hz => ?_
      have hn := sub_ne_zero.mpr ((hs α).mp hα).2
      refine ⟨(Complex.exp (α X) - 1)⁻¹ • z, ?_⟩
      rw [map_smul, hD α z hz, inv_smul_smul₀ hn]
  rw [← finrank_range_baseChange_complex, LinearMap.baseChange_sub, LinearMap.baseChange_id]
  change Module.finrank ℂ (LinearMap.range D) = _
  rw [he, Langlands.Plancherel.finrank_biSup_eq_sum (R.iSupIndep_cartanRootSpace ht.1)]
  exact (Finset.sum_congr rfl fun α hα => R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan
    (show R.IsCartanRoot 𝔱 α from ((hs α).mp hα).1)).trans (by simp)

/-- At half a period of a compact Cartan, the rank of the adjoint operator minus the
identity is twice the number of positive roots contributing a minus sign to the
exponential of the half sum at the full period. -/
theorem exists_halfPeriod_rank (ht : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hd : R.IsPositiveSystem 𝔱 Δ) (Y : 𝔱)
    (hY : R.exp ((Y + Y : 𝔱) : R.lieAlgebra) = 1) :
    ∃ n : ℕ, Module.finrank ℝ (LinearMap.range
      ((R.adjoint (R.exp Y)).toLinearMap - LinearMap.id)) = 2 * n ∧
      Complex.exp (rho Δ (Y + Y)) = (-1 : ℂ) ^ n := by
  classical
  have hf : Δ.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset
    fun _ h => IsPositiveSystem.isRoot R 𝔱 hd h
  let s := hf.toFinset.filter fun α => Complex.exp (α Y) ≠ 1
  have hs (α) : α ∈ s ↔ α ∈ Δ ∧ Complex.exp (α Y) ≠ 1 := by
    simp only [s, Finset.mem_filter, hf.mem_toFinset]
  refine ⟨s.card, ?_, ?_⟩
  · have hdis : Disjoint s (s.image Neg.neg) := by
      refine Finset.disjoint_left.mpr fun α ha hb => ?_
      obtain ⟨β, hb', rfl⟩ := Finset.mem_image.mp hb
      have h₁ := ((hs β).mp hb').1
      have h₂ := ((hs (-β)).mp ha).1
      obtain ⟨X₀, -, rfl⟩ := hd
      exact h₁.2.not_ge (by simpa using h₂.2.le)
    rw [finrank_adjoint_sub_id ht Y (s ∪ s.image Neg.neg), Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ neg_injective, two_mul]
    intro α
    rw [Finset.mem_union, hs, Finset.mem_image]
    constructor
    · rintro (⟨ha, hn⟩ | ⟨β, hb, rfl⟩)
      · exact ⟨IsPositiveSystem.isRoot R 𝔱 hd ha, hn⟩
      · obtain ⟨hβ, hn⟩ := (hs β).mp hb
        exact ⟨(compactCartanRootNegation R 𝔱 ht β (IsPositiveSystem.isRoot R 𝔱 hd hβ)).2,
          by simpa [Complex.exp_neg] using hn⟩
    · rintro ⟨ha, hn⟩
      rcases R.mem_or_neg_mem_of_isPositiveSystem ht hd ha with hp | hm
      · exact .inl ⟨hp, hn⟩
      · exact .inr ⟨-α, (hs _).mpr ⟨hm, by simpa [Complex.exp_neg] using hn⟩, neg_neg α⟩
  · have he : rho Δ (Y + Y) = ∑ α ∈ hf.toFinset, α Y := by
      rw [rho, finsum_mem_eq_finite_toFinset_sum _ hf, map_add, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul]
      ring
    rw [he, Complex.exp_sum]
    have hprod : ∏ α ∈ s, Complex.exp (α Y) = ∏ α ∈ hf.toFinset, Complex.exp (α Y) := by
      refine Finset.prod_subset (Finset.filter_subset _ _) fun α ha h => ?_
      exact by_contra fun hn => h ((hs α).mpr ⟨hf.mem_toFinset.mp ha, hn⟩)
    rw [← hprod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun α ha => ?_
    obtain ⟨hΔ, hn⟩ := (hs α).mp ha
    obtain ⟨ξ, -, hξ⟩ := R.isAnalyticallyIntegral_of_isRoot ht (IsPositiveSystem.isRoot R 𝔱 hd hΔ)
    apply (sq_eq_one_iff.mp _).resolve_left hn
    rw [sq, ← Complex.exp_add, ← map_add, ← hξ (Y + Y) 1 hY.symm, map_one, Units.val_one]

end Langlands.RealReductive.RealReductiveGroup
