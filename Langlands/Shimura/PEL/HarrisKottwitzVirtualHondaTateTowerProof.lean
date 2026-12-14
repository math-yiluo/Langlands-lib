import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateTower
import Langlands.Geometry.FormalGroup.PDivisibleRationalInjectivity
import Langlands.AbelianScheme.IsogenyActionDescent
import Langlands.AbelianScheme.HomTateInjectiveProof
import Batteries.Tactic.OpenPrivate

/-! # Detecting homomorphisms on the finite flat torsion schemes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme
open scoped TensorProduct Padic CategoryTheory.MonObj
open private Langlands.AbelianScheme.exists_integral_representative from
  Langlands.AbelianScheme.HomTateInjectiveProof

namespace Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.GroupScheme

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (A B : AbelianScheme (Spec (CommRingCat.of k)))

local notation "F" => pDivisibleGroupFunctor (CommRingCat.of k) p

private theorem tower_dvd (f : A ⟶ B) (hf : ((F).map f).app 1 = 0) :
    ∃ g : A ⟶ B, p • g = f := by
  have hz : torsionMap (groupHom f) (p : ℤ) = 1 := by
    have h := congrArg Additive.toMul hf
    change torsionMap (groupHom f) ((p ^ 1 : ℕ) : ℤ) = 1 at h
    rw [pow_one] at h
    exact h
  have hq : AbelianScheme.IsIsogeny (p • 𝟙 A) := by
    change GroupScheme.IsIsogeny (groupHom (p • 𝟙 A))
    rw [Tate.groupHom_nsmul_id]
    exact GroupScheme.multiplicationIsogeny _ A.toGrp inferInstance inferInstance inferInstance _
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hk : KillsKernel (p • 𝟙 A) f := by
    unfold KillsKernel
    rw [Tate.groupHom_nsmul_id]
    have h := torsionMap_ι (groupHom f) (p : ℤ)
    rw [hz, MonObj.one_comp] at h
    exact h.symm
  exact ⟨IsogenyActionDescent.lift hq f hk, by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using IsogenyActionDescent.fac hq f hk⟩

/-- Divisibility in the kernel can be iterated because the tower Hom is
p-torsion free. Separatedness of the source then gives faithfulness. -/
theorem virtualTowerInjection : VirtualTowerInjectionStatement p A B := by
  have := (homFiniteFreeField k A B).1
  let f : (A ⟶ B) →ₗ[ℤ] ((F).obj A ⟶ (F).obj B) := (F).mapAddHom.toIntLinearMap
  let L := f.liftBaseChange ℤ_[p]
  change Function.Injective L
  have hdiv (x : ℤ_[p] ⊗[ℤ] (A ⟶ B)) (hx : L x = 0) :
      ∃ y, x = (p : ℤ_[p]) • y ∧ L y = 0 := by
    obtain ⟨a, y, ha⟩ := Langlands.AbelianScheme.exists_integral_representative p x
    have hz : ((F).map a + (p : ℤ_[p]) • L y) = 0 := by
      rw [ha, map_add, map_smul] at hx
      simp only [L, LinearMap.liftBaseChange_tmul, one_smul] at hx
      exact hx
    rw [PDivisibleGroup.Hom.natCast_smul] at hz
    have h₁ := congrArg (fun z : (F).obj A ⟶ (F).obj B => z.app 1) hz
    change ((F).map a + p • L y).app 1 = (0 : (F).obj A ⟶ (F).obj B).app 1 at h₁
    have hkill := PDivisibleGroup.level_nsmul_id_eq_zero ((F).obj B) 1
    rw [pow_one] at hkill
    have hkill' := congrArg (fun z => (L y).app 1 ≫ z) hkill
    simp only [Preadditive.comp_nsmul, Category.comp_id, Limits.comp_zero] at hkill'
    rw [PDivisibleGroup.Hom.add_app, PDivisibleGroup.Hom.nsmul_app, hkill', add_zero,
      PDivisibleGroup.Hom.zero_app] at h₁
    obtain ⟨b, hb⟩ := tower_dvd p A B a h₁
    let z := (1 : ℤ_[p]) ⊗ₜ[ℤ] b + y
    have hz' : x = (p : ℤ_[p]) • z := by
      rw [ha, ← hb, ← TensorProduct.smul_tmul]
      simp only [z, smul_add, TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul]
    refine ⟨z, hz', ?_⟩
    rw [hz', map_smul, PDivisibleGroup.Hom.natCast_smul] at hx
    apply PDivisibleGroup.Hom.pPower_nsmul_injective 1
    simpa only [pow_one, smul_zero] using hx
  have hpow (n : ℕ) (x : ℤ_[p] ⊗[ℤ] (A ⟶ B)) (h : L x = 0) :
      ∃ y, x = (p : ℤ_[p]) ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨z, rfl, hz⟩ := hdiv x h
      obtain ⟨w, hw⟩ := ih z hz
      exact ⟨w, by rw [hw, pow_succ', mul_smul]⟩
  apply L.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  let b := Module.Free.chooseBasis ℤ_[p] (ℤ_[p] ⊗[ℤ] (A ⟶ B))
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨y, hy⟩ := hpow n x hx
  have hdvd : (p : ℤ_[p]) ^ n ∣ b.repr x i := ⟨b.repr y i, by rw [hy, map_smul]; rfl⟩
  have hz : PadicInt.toZModPow n (b.repr x i) = 0 := by
    change b.repr x i ∈ RingHom.ker (PadicInt.toZModPow n)
    rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simpa using hz

end Langlands.Shimura.PEL.KottwitzPointCount
