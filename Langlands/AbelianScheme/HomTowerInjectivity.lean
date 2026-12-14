import Langlands.AbelianScheme.HomTateInjectiveProof
import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.Geometry.FormalGroup.PDivisibleRationalInjectivity

/-! # Injectivity on Hom groups after passage to the p-divisible group -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.AbelianScheme
open GroupScheme
open private exists_integral_representative from Langlands.AbelianScheme.HomTateInjectiveProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] (A B : AbelianScheme (Spec (CommRingCat.of k)))
  (p : ℕ) [Fact p.Prime]
local notation "P" => pDivisibleGroupFunctor (CommRingCat.of k) p

/-- The extension of restriction of abelian morphisms to the full tower. -/
def homTowerMap : ℤ_[p] ⊗[ℤ] (A ⟶ B) →ₗ[ℤ_[p]] (A.pDivisibleGroup p ⟶ B.pDivisibleGroup p) :=
  ((P).mapAddHom (X := A) (Y := B)).toIntLinearMap.liftBaseChange ℤ_[p]

@[simp] theorem homTowerMap_tmul (a : ℤ_[p]) (f : A ⟶ B) :
    homTowerMap A B p (a ⊗ₜ[ℤ] f) = a • (P).map f := rfl

private theorem factor_of_kills_level (f : A ⟶ B) (hf : ((P).map f).app 1 = 0) :
    ∃ g : A ⟶ B, p • g = f := by
  have ht : torsionMap (groupHom f) ((p ^ 1 : ℕ) : ℤ) = 1 := congrArg Additive.toMul hf
  rw [pow_one] at ht
  have hi := GroupScheme.multiplicationIsogeny _ A.toGrp A.smooth A.proper
    A.geometricallyConnected (p : ℤ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hker : kernelι (GroupScheme.multiplication A.toGrp (p : ℤ)) ≫ groupHom f = 1 := by
    change GroupScheme.torsionι A.toGrp (p : ℤ) ≫ groupHom f = 1
    rw [← torsionMap_ι, ht]
    apply Grp.hom_ext
    exact MonObj.one_comp _
  let g : A ⟶ B := Additive.ofMul (IsogenyFactorization.lift hi (groupHom f) hker)
  refine ⟨g, ?_⟩
  rw [← Category.id_comp g, ← Preadditive.nsmul_comp]
  apply Additive.toMul.injective
  change groupHom (p • 𝟙 A) ≫ groupHom g = groupHom f
  rw [Tate.groupHom_nsmul_id]
  exact IsogenyFactorization.fac hi (groupHom f) hker

/-- Divisibility by the residue characteristic is detected on the tower. -/
theorem homTowerMap_dvd_prime {x : ℤ_[p] ⊗[ℤ] (A ⟶ B)}
    {z : A.pDivisibleGroup p ⟶ B.pDivisibleGroup p}
    (hx : homTowerMap A B p x = (p : ℤ_[p]) • z) : ∃ y, x = (p : ℤ_[p]) • y := by
  obtain ⟨f, y, hxy⟩ := exists_integral_representative p x
  have hmap : (P).map f = p • (z - homTowerMap A B p y) := by
    rw [← PDivisibleGroup.Hom.natCast_smul, smul_sub, eq_sub_iff_add_eq]
    rw [hxy, _root_.map_add, _root_.map_smul, homTowerMap_tmul, one_smul] at hx
    exact hx
  have hf : ((P).map f).app 1 = 0 := by
    have hl := (A.pDivisibleGroup p).level_nsmul_id_eq_zero 1
    rw [pow_one] at hl
    rw [hmap, PDivisibleGroup.Hom.nsmul_app, ← Category.id_comp
      ((z - homTowerMap A B p y).app 1), ← Preadditive.nsmul_comp, hl, Limits.zero_comp]
  obtain ⟨g, hg⟩ := factor_of_kills_level A B p f hf
  refine ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] g + y, ?_⟩
  rw [hxy, ← hg, smul_add, TensorProduct.tmul_smul]
  simp only [Nat.cast_smul_eq_nsmul]

/-- Injectivity over the p-adic integers, including in characteristic p. -/
theorem homTowerMap_injective : Function.Injective (homTowerMap A B p) := by
  have := (homFiniteFreeField k A B).1
  let F := homTowerMap A B p
  have hpow (n : ℕ) (x : ℤ_[p] ⊗[ℤ] (A ⟶ B)) (h : F x = 0) :
      ∃ y, x = (p : ℤ_[p]) ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, rfl⟩ := homTowerMap_dvd_prime A B p (x := x)
        (z := 0) (by rw [smul_zero]; exact h)
      have hy : F y = 0 := by
        apply PDivisibleGroup.Hom.pPower_nsmul_injective 1
        dsimp only
        rw [pow_one, smul_zero, ← PDivisibleGroup.Hom.natCast_smul, ← map_smul, h]
      obtain ⟨w, hw⟩ := ih y hy
      exact ⟨w, by rw [hw, pow_succ', mul_smul]⟩
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  let b := Module.Free.chooseBasis ℤ_[p] (ℤ_[p] ⊗[ℤ] (A ⟶ B))
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply (PadicInt.ext_of_toZModPow).mp
  intro n
  obtain ⟨y, hy⟩ := hpow n x hx
  have hdvd : (p : ℤ_[p]) ^ n ∣ b.repr x i := ⟨b.repr y i, by rw [hy, map_smul]; rfl⟩
  have hz : PadicInt.toZModPow n (b.repr x i) = 0 := by
    change b.repr x i ∈ RingHom.ker (PadicInt.toZModPow n)
    rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simpa using hz

end Langlands.AbelianScheme
