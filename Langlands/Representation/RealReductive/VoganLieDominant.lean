import Langlands.Representation.RealReductive.VoganLieHighest
import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.RegularReflectionOrbit

/-! # Strict dominance of the shifted highest weight -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe q v
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {H : LieSubalgebra ℂ Q}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Q →ₗ⁅ℂ⁆ Module.End ℂ V}
  {Y : H} {μ : Module.Dual ℂ H} {v : V}

/-- Strict positivity of the real part on coroots positive for `Y`. -/
def StrictlyDominant (Y : H) (f : Module.Dual ℂ H) : Prop :=
  ∀ i : ReflectionRoot H, 0 < (i.root Y).re → 0 < (f i.coroot).re

theorem IsHighest.coroot_nat (hv : IsHighest π Y μ v) (hl : LocallyFinite π)
    (i : ReflectionRoot H) (hi : 0 < (i.root Y).re) : ∃ n : ℕ, μ i.coroot = n := by
  obtain ⟨e,f,he,hf,hef⟩ := i.bracket
  have ht : IsSl2Triple (i.coroot : Q) e f := by
    refine ⟨?_,hef,?_,?_⟩
    · intro hz
      have h : i.coroot = 0 := Subtype.ext hz
      exact two_ne_zero (i.two.symm.trans (by simp [h]))
    · have h : ⁅(i.coroot : Q),e⁆ = i.root i.coroot • e := (mem_weightSpace _ _).mp he _
      simpa only [i.two,two_smul] using h
    · have h : ⁅(i.coroot : Q),f⁆ = -i.root i.coroot • f := (mem_weightSpace _ _).mp hf _
      simpa only [i.two,neg_smul,two_smul] using h
  have hsub : (weightSpace Q ⇑i.root : Submodule ℂ Q) ≤ positiveRootSubmodule H Y := by
    unfold positiveRootSubmodule
    exact le_iSup_of_le (⇑i.root) (le_iSup_of_le hi le_rfl)
  have hpos := hsub he
  obtain ⟨E,hE,he',hs⟩ := hl v
  let _ : LieRingModule Q E := LieRingModule.compLieHom _ (onStable π E hs)
  let _ : LieModule ℂ Q E := LieModule.compLieHom _ (onStable π E hs)
  have hp : ht.HasPrimitiveVectorWith (⟨v,he'⟩ : E) (μ i.coroot) :=
    ⟨fun h => hv.1 (congrArg Subtype.val h),Subtype.ext (hv.2.1 _),Subtype.ext (hv.2.2 e hpos)⟩
  exact hp.exists_nat

variable (B : WeightBasis H) (hC : IsSplitCartan H)
include hC

theorem exists_reflectionRoot (a : Fin B.n) (ha : ⇑(B.w a) ≠ 0) :
    ∃ i : ReflectionRoot H, i.root = B.w a := by
  obtain ⟨e,he,f,hf,h,hef,hα⟩ := hC.exists_sl2 _ ha (B.weightSpace_ne_bot a)
  exact ⟨⟨B.w a,h,hα,e,f,he,hf,hef⟩,rfl⟩

variable [FiniteDimensional ℂ Q]

theorem compact_perm (w : rootReflectionGroup H) :
    ∃ p : Equiv.Perm (Fin B.n), ∀ a, w.val (B.w a) = B.w (p a) := by
  obtain ⟨p,hp⟩ := exists_perm_weightBasis (d := ad ℂ Q) B.b B.w
    (fun a x => (mem_weightSpace _ _).mp (B.mem a) x) hC w
  exact ⟨p,fun a => (hp a).symm⟩

private theorem rho_real (i : ReflectionRoot H) : (B.rho Y i.coroot).im = 0 := by
  rw [WeightBasis.rho,LinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div,LinearMap.sum_apply,
    Complex.div_ofNat_im,Complex.im_sum]
  suffices (∑ a ∈ Finset.univ.filter (fun a => 0 < (B.w a Y).re),
      (B.w a i.coroot).im) = 0 by rw [this,zero_div]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨j,hj⟩ := exists_reflectionRoot B hC a
    (B.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne')
  obtain ⟨n,hn⟩ := j.exists_int i hC
  rw [← hj,hn,Complex.intCast_im]

/-- Reflecting the half sum in a positive root strictly lowers its real
value at the chamber element. -/
theorem rho_dominant (Y : H) : StrictlyDominant Y (B.rho Y) := by
  intro i hi
  obtain ⟨p,hp⟩ := compact_perm B hC i.reflection
  have hlt : (i.reflection.val (B.rho Y) Y).re < (B.rho Y Y).re := by
    simp only [WeightBasis.rho,map_smul,map_sum,LinearMap.smul_apply,smul_eq_mul,
      inv_mul_eq_div,Complex.div_ofNat_re,LinearMap.sum_apply,Complex.re_sum,hp]
    simp only [Finset.sum_filter]
    apply div_lt_div_of_pos_right _ (by norm_num)
    conv_rhs => rw [← Equiv.sum_comp p]
    apply Finset.sum_lt_sum
    · intro a _
      split_ifs <;> linarith
    · obtain ⟨a,ha⟩ := B.exists_index i.weightSpace_ne_bot
      have ha' : B.w a = i.root := LinearMap.coe_injective ha
      have hpa : B.w (p a) = -i.root := by
        rw [← hp,ha',i.reflection_apply,i.two,two_smul]
        abel
      refine ⟨a,Finset.mem_univ _,?_⟩
      simp only [ha',hpa,LinearMap.neg_apply,Complex.neg_re,ite_eq_left hi,ite_eq_right
        (not_lt.mpr (neg_nonpos.mpr hi.le))]
      exact neg_neg_of_pos hi
  rw [i.reflection_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,rho_real B hC,zero_mul,sub_zero] at hlt
  exact pos_of_mul_pos_left (by linarith : 0 < (B.rho Y i.coroot).re * (i.root Y).re) hi.le

theorem IsHighest.shift_dominant (hv : IsHighest π Y μ v) (hl : LocallyFinite π) :
    StrictlyDominant Y (μ + B.rho Y) := by
  intro i hi
  obtain ⟨n,hn⟩ := hv.coroot_nat hl i hi
  rw [LinearMap.add_apply,Complex.add_re,hn,Complex.natCast_re]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (rho_dominant B hC Y i hi)

end Langlands.RealReductive.VoganLieResolution
