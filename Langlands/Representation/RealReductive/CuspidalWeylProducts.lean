import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.CartanInvariantIntegralChange
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.CartanRootAction

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CuspidalWeyl

attribute [local instance 100] LieRing.ofAssociativeRing
open Classical
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
local notation "V" => (𝔱 →ₗ[ℝ] ℂ)


theorem finite_system (ht : R.IsCompactCartan 𝔱) {Δ : Set V} (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∃ P : Finset V, R.IsCartanPositiveSystem 𝔱 P ∧ (P : Set V) = Δ := by
  obtain ⟨X,hX,rfl⟩ := hΔ
  exact ⟨_, R.isCartanPositiveSystem_compactCartanPositiveFinset ht hX,
    R.coe_compactCartanPositiveFinset ht X⟩

theorem rho_change {P Q : Finset V} (hP : R.IsCartanPositiveSystem 𝔱 P) (hQ : R.IsCartanPositiveSystem 𝔱 Q) :
    rho (Q : Set V) - rho (P : Set V) = ∑ α ∈ Q \ P, α := by
  rw [R.rho_coe_finset_eq_rhoFunctional, R.rho_coe_finset_eq_rhoFunctional,
    rhoFunctional_sub_eq_sum_sdiff hP hQ]

theorem change_integral {P Q : Finset V} (ht : R.IsCompactCartan 𝔱)
    (hP : R.IsCartanPositiveSystem 𝔱 P) (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    {lam : V} (hi : R.IsAnalyticallyIntegral 𝔱 (lam - rho (P : Set V))) :
    R.IsAnalyticallyIntegral 𝔱 (lam - rho (Q : Set V)) := by
  rw [← sub_sub_sub_cancel_right lam (rho (Q : Set V)) (rho (P : Set V)), rho_change hP hQ]
  exact (R.analyticallyIntegralForms 𝔱).sub_mem hi
    ((R.analyticallyIntegralForms 𝔱).sum_mem fun α ha =>
      R.isAnalyticallyIntegral_of_isRoot ht (hQ.isCartanRoot (Finset.mem_sdiff.mp ha).1))

/-- The factor left by the absolute discriminant after removing the character denominator. -/
def factor (P : Finset V) (X : 𝔱) : ℂ := ∏ α ∈ P, (1 - Complex.exp (α X))

theorem factor_change {P Q : Finset V} (hP : R.IsCartanPositiveSystem 𝔱 P) (hQ : R.IsCartanPositiveSystem 𝔱 Q)
    (X : 𝔱) : Complex.exp ((rho (Q : Set V) - rho (P : Set V)) X) * factor P X =
      (-1 : ℂ) ^ (Q \ P).card * factor Q X := by
  let f (α : V) := 1 - Complex.exp (α X)
  have he : (∏ α ∈ P \ Q, f α) = ∏ α ∈ Q \ P, f (-α) := by
    refine Finset.prod_nbij' Neg.neg Neg.neg (fun _ => hQ.neg_mem_sdiff hP)
      (fun _ => hP.neg_mem_sdiff hQ) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
    intro α _
    simp
  have hs : P \ (P ∩ Q) = P \ Q := by ext; simp
  have ht : Q \ (P ∩ Q) = Q \ P := by ext; simp
  rw [rho_change hP hQ, LinearMap.sum_apply, Complex.exp_sum]
  change _ * (∏ α ∈ P, f α) = _ * (∏ α ∈ Q, f α)
  rw [← Finset.prod_sdiff (show P ∩ Q ⊆ P from Finset.inter_subset_left), hs, he,
    ← Finset.prod_sdiff (show P ∩ Q ⊆ Q from Finset.inter_subset_right), ht,
    ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun α _ => ?_
  simp only [f, LinearMap.neg_apply, Complex.exp_neg, mul_sub, mul_one,
    mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  ring

theorem factor_disc {P : Finset V} (ht : R.IsCompactCartan 𝔱) (hP : R.IsCartanPositiveSystem 𝔱 P)
    (X : 𝔱) (t : R.compactCartanSubgroup 𝔱) (hx : (t : G) = R.exp X) :
    ((|R.weylDiscriminant (t : G)| : ℝ) : ℂ) = factor P X * factor P (-X) := by
  have he : (R.weylDiscriminant (t : G) : ℂ) = factor P X * factor P (-X) := by
    refine (weylDiscriminant_eq_rootProduct ht.isThetaStableCartan hP
      (R.compactCartanToCartan ht t)).trans ?_
    unfold factor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α ha => ?_
    rw [cartanRootCharacter_eq_exp_of_coe_eq_exp ht.isThetaStableCartan (hP.isCartanRoot ha)
      X _ hx, map_neg, Complex.exp_neg]
  have hc : factor P (-X) = starRingEnd ℂ (factor P X) := by
    unfold factor
    rw [map_prod]
    refine Finset.prod_congr rfl fun α ha => ?_
    have him := (compactCartanRootNegation R 𝔱 ht α (hP.isCartanRoot ha)).1 X
    have hz : -(α X) = starRingEnd ℂ (α X) := by
      apply Complex.ext <;> simp [him]
    rw [map_sub, map_one, map_neg, hz, Complex.exp_conj]
  rw [hc, Complex.mul_conj] at he ⊢
  rw [Complex.ofReal_injective he, abs_of_nonneg (Complex.normSq_nonneg _)]

end Langlands.RealReductive.RealReductiveGroup.CuspidalWeyl
