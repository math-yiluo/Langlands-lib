import Langlands.AbelianScheme.HomIsocrystalInjectivity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittFixed
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRational
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Faithfulness over the rational Witt vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
open AbelianScheme DieudonneModule

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

private theorem independent_of_fixed {ι L E : Type*} [Field L] [AddCommGroup E] [Module L E]
    (σ : L ≃+* L) (v : ι → E)
    (hσ : ∀ (s : Finset ι) (c : ι → L), ∑ j ∈ s, c j • v j = 0 →
      ∑ j ∈ s, σ (c j) • v j = 0)
    (hfix : ∀ (s : Finset ι) (c : ι → L), (∀ j ∈ s, σ (c j) = c j) →
      ∑ j ∈ s, c j • v j = 0 → ∀ i ∈ s, c i = 0) : LinearIndependent L v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hc i hi
    by_contra hn
    let b := fun j => (c i)⁻¹ * c j
    have hb : ∑ j ∈ s, b j • v j = 0 := by
      simp only [b, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have hbi : b i = 1 := inv_mul_cancel₀ hn
    have he : ∑ j ∈ s.erase i, (σ (b j) - b j) • v j = 0 := by
      rw [← Finset.add_sum_erase _ _ hi] at hb
      have hs := hσ s b (by rw [← Finset.add_sum_erase _ _ hi]; exact hb)
      rw [← Finset.add_sum_erase _ _ hi, hbi, map_one] at hs
      rw [hbi] at hb
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (add_left_cancel (hs.trans hb.symm))
    have hfixed : ∀ j ∈ s, σ (b j) = b j := by
      intro j hj
      by_cases h : j = i
      · rw [h, hbi, map_one]
      exact sub_eq_zero.mp (ih _ (Finset.erase_ssubset hi) _ he j (Finset.mem_erase.mpr ⟨h, hj⟩))
    exact one_ne_zero (hbi.symm.trans (hfix s b hfixed hb i hi))

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (Δ : VirtualDieudonne p k) (B : AbelianScheme (Spec (CommRingCat.of k)))
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "S" => (M).RationalSpace
local notation "j" => padicToWittFraction p k
local notation "σ" => WittVector.FractionRing.frobenius p k

/-- Pullback on the rational module viewed as a rational linear map. -/
def pullLinear :
    letI := Δ.charP
    letI := Δ.perfect
    letI : CharZero L := charZero_of_injective_ringHom (j).injective
    Hom0 B B →ₗ[ℚ] Module.End L S := by
  letI := Δ.charP
  letI := Δ.perfect
  letI : CharZero L := charZero_of_injective_ringHom (j).injective
  exact (AddMonoidHom.mk' (Δ.pull p k B B) (Δ.pull_add (X := B) (Y₁ := B))).toRatLinearMap

/-- No additional linear relation among rational endomorphisms arises after
passing to the full field of rational Witt vectors. -/
theorem pullLinear_injective :
    letI := Δ.charP
    letI := Δ.perfect
    letI : CharZero L := charZero_of_injective_ringHom (j).injective
    Function.Injective ((pullLinear Δ B).liftBaseChange L) := by
  let := Δ.charP
  let := Δ.perfect
  let : CharZero L := charZero_of_injective_ringHom (j).injective
  let b := Module.Free.chooseBasis ℚ (Hom0 B B)
  let v := (pullLinear Δ B) ∘ b
  apply (LinearMap.liftBaseChange_injective_iff _ b).mpr
  apply independent_of_fixed (σ) v
  · intro s c hc
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ : ∃ y, (M).rationalFrobenius y = x :=
      ⟨(M).rationalVerschiebung ((p : L)⁻¹ • x), by
        rw [rationalFV, smul_inv_smul₀ (WittVector.FractionRing.p_nonzero p k)]⟩
    have h := congrArg (M).rationalFrobenius (DFunLike.congr_fun hc y)
    have hf (i) : (M).rationalFrobenius (v i y) = v i ((M).rationalFrobenius y) :=
      Δ.realization.rationalMap_intertwines (virtualTowerMap p k (X := B) (Y := B) (b i)) y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      map_sum, LinearMap.map_smulₛₗ, hf, map_zero] at h ⊢
    exact h
  · intro s c hfix hc i hi
    classical
    have ha (l) : ∃ a : ℚ_[p], l ∈ s → j a = c l := by
      by_cases hl : l ∈ s
      · obtain ⟨a, h⟩ := fixed p k _ (hfix l hl)
        exact ⟨a, fun _ => h⟩
      exact ⟨0, fun h => (hl h).elim⟩
    choose a ha using ha
    have ht : ∑ l ∈ s, a l • (b.baseChange ℚ_[p]) l = 0 := by
      apply rationalHomTowerMap_injective p B B
      apply Δ.realization.rationalMap_injective
      rw [map_zero, map_zero, map_sum, map_sum, ← hc]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_smul, Δ.realization.rationalMap_smul, ha l hl, Module.Basis.baseChange_apply,
        rationalHomTowerMap_tmul, one_smul]
      rfl
    rw [← ha i hi, linearIndependent_iff'.mp (b.baseChange ℚ_[p]).linearIndependent s a ht i hi,
      map_zero]

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
