import Langlands.Endoscopy.Rigid.IsocrystalTorus
import Langlands.Geometry.Building.Kottwitz.TorusCocharacterTower
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Mathlib.Algebra.Category.Grp.Injective

/-! # Detecting a Newton cocharacter on the kernel -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false

theorem cocharacterEvalHom_zero (b : Kˣ) :
    cocharacterEvalHom (0 : Ylat F K S) b = 1 := by
  change (coefficientEvaluation F K S (Additive.ofMul b ⊗ₜ[ULift.{u} ℤ] (0 : Ylat F K S))).toMul = 1
  rw [TensorProduct.tmul_zero, map_zero, toMul_zero]

theorem cocharacterEvalHom_add (x y : Ylat F K S) (b : Kˣ) :
    cocharacterEvalHom (x + y) b = cocharacterEvalHom x b * cocharacterEvalHom y b := by
  change (coefficientEvaluation F K S (Additive.ofMul b ⊗ₜ[ULift.{u} ℤ] (x + y))).toMul = _
  rw [TensorProduct.tmul_add, map_add]
  rfl

theorem cocharacterEvalHom_nsmul (n : ℕ) (x : Ylat F K S) (b : Kˣ) :
    cocharacterEvalHom (n • x) b = cocharacterEvalHom x (b ^ n) := by
  induction n with
  | zero => rw [zero_smul, cocharacterEvalHom_zero, pow_zero, map_one]
  | succ n ih => rw [succ_nsmul, cocharacterEvalHom_add, ih, pow_succ, map_mul]

theorem cocharacterEvalHom_galois [IsGalois F K] (σ : Gal(K/F)) (x : Ylat F K S) (b : Kˣ) :
    σ • cocharacterEvalHom x b =
      cocharacterEvalHom (LocalDuality.torusAction F K S σ x) (Units.map σ.toMonoidHom b) :=
  congrArg Additive.toMul (coefficientEvaluation_galois_tmul F K S σ (Additive.ofMul b) x).symm

/-- Evaluation on units distinguishes the geometric cocharacters of a torus. -/
theorem cocharacterEvalHom_injective [CharZero F] [IsSepClosure F K] (hS : IsTorus S.toGrp) :
    Function.Injective (cocharacterEvalHom (F := F) (K := K) (S := S)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let b : Kˣ := Units.mk0 2 (by norm_num)
  have hb : ¬ IsOfFinOrder b := by
    intro h
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have hh : (2 : K) ^ n = 1 := by simpa [b] using congrArg Units.val he
    have hnat : (2 : ℕ) ^ n = 1 := by exact_mod_cast hh
    exact (ne_of_gt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne')) hnat
  intro x y h
  apply Geometry.Building.Kottwitz.coefficientEvaluation_tmul_injective F K S
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure S hS)
    (x := Additive.ofMul b) hb
  exact Additive.toMul.injective (DFunLike.congr_fun h b)

/-- A unit admits compatible rational powers in characteristic zero over a separably closed field. -/
theorem exists_rational_powers_of_unit [IsSepClosed K] [CharZero K] (u : Kˣ) :
    ∃ d : ℚ →ₗ[ℤ] Additive Kˣ, d 1 = Additive.ofMul u := by
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    let : NeZero (n : K) := ⟨by exact_mod_cast hn⟩
    obtain ⟨z,hz⟩ := IsSepClosed.exists_pow_nat_eq (a.toMul : K) n
    have hz' : z ≠ 0 := by
      intro he
      rw [he, zero_pow hn] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz'), ?_⟩
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul]
    exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz)
  let : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i := LinearMap.toSpanSingleton ℤ ℚ 1
  have hi : Function.Injective i := by
    intro m n he
    simp [i] at he
    exact he
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property i hi
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul u))
  exact ⟨d, by simpa [i] using DFunLike.congr_fun hd (1 : ℤ)⟩

/-- Every unit occurs at any prescribed finite level of the pro-torus. -/
theorem dPoints_surjective [IsGalois F K] [CharZero F] [IsSepClosure F K]
    (N : OpenNormalSubgroup Gal(K/F)) :
    Function.Surjective (fun x : DPoints F K => x.val N) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  intro u
  obtain ⟨d,hd⟩ := exists_rational_powers_of_unit u
  let e (M : OpenNormalSubgroup Gal(K/F)) : ℚ := (M : Subgroup Gal(K/F)).index
  have hne (M) : e M ≠ 0 := Nat.cast_ne_zero.mpr (index_ne_zero_of_openNormal M)
  refine ⟨⟨fun M => (d (e N / e M)).toMul, fun M M' h => ?_⟩, ?_⟩
  · change (d (e N / e M')).toMul ^ _ = (d (e N / e M)).toMul
    rw [← toMul_nsmul, ← map_nsmul, nsmul_eq_mul]
    have he : ((M' : Subgroup Gal(K/F)).relIndex M : ℚ) * e M = e M' := by
      unfold e
      exact_mod_cast Subgroup.relIndex_mul_index h
    congr 2
    rw [← mul_div_assoc, div_eq_div_iff (hne M') (hne M), mul_right_comm, he, mul_comm]
  · change (d (e N / e N)).toMul = u
    rw [div_self (hne N), hd, toMul_ofMul]

/-- A Newton parameter at a fixed level is determined by its restriction map. -/
theorem dPoints_eval_ext [IsGalois F K] [CharZero F] [IsSepClosure F K]
    (hS : IsTorus S.toGrp) (N : OpenNormalSubgroup Gal(K/F)) {y z : Ylat F K S}
    (h : ∀ x : DPoints F K, cocharacterEvalHom y (x.val N) = cocharacterEvalHom z (x.val N)) :
    y = z := by
  apply cocharacterEvalHom_injective hS
  exact MonoidHom.ext ((dPoints_surjective N).forall.mpr h)

end Langlands.Endoscopy.Rigid
