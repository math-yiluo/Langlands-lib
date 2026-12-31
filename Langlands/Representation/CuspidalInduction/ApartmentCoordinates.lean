import Langlands.Representation.CuspidalInduction.Cube
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A rational cocharacter evaluated at a uniformizer translates by minus the
cocharacter. We use all cocharacters and only afterwards quotient by central
directions. The resulting compact set has no regularity or interior condition. -/
noncomputable section
namespace CuspidalInduction
open Module
open scoped TensorProduct
universe u v w z p q
variable {I : Type u} [Finite I] {L : Type v} [AddCommGroup L]
  (b : Basis I ℤ L)

theorem integral_vector (n : I → ℤ) :
    (b.baseChange ℝ).equivFun.symm (fun i => (n i : ℝ)) =
      (1 : ℝ) ⊗ₜ[ℤ] (b.equivFun.symm n) := by
  let _ := Fintype.ofFinite I
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply,TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Basis.baseChange_apply,TensorProduct.smul_tmul',TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      zsmul_eq_mul,smul_eq_mul,mul_one]

variable {D : Type w} [AddCommGroup D] [Module ℝ D]
  {A : Type z} [AddTorsor D A] {X : Type p}
  (q : (ℝ ⊗[ℤ] L) →ₗ[ℝ] D) (o : A) (c : A → X)

def coordPoint (v : I → ℝ) : A :=
  q ((b.baseChange ℝ).equivFun.symm v) +ᵥ o

theorem coordPoint_surjective (hq : Function.Surjective q) :
    Function.Surjective (coordPoint b q o) := by
  intro a
  obtain ⟨w,hw⟩ := hq (a -ᵥ o)
  refine ⟨(b.baseChange ℝ).equivFun w,?_⟩
  rw [coordPoint,LinearEquiv.symm_apply_apply,hw,vsub_vadd]

theorem coordPoint_vsub (x y : I → ℝ) :
    coordPoint b q o y -ᵥ coordPoint b q o x = q ((b.baseChange ℝ).equivFun.symm (y-x)) := by
  rw [coordPoint,coordPoint,vadd_vsub_vadd_cancel_right,map_sub,map_sub]

variable {G : Type q} [Group G] [MulAction G X]

theorem cube_period
    (translations : ∀ l : L, ∃ g : G, ∀ a : A, g • c a = c (q ((-1:ℝ) ⊗ₜ[ℤ] l) +ᵥ a))
    (n : I → ℤ) :
    ∃ g : G, ∀ v : I → ℝ, g • (c (coordPoint b q o v)) =
      c (coordPoint b q o (fun i => v i - (n i : ℝ))) := by
  obtain ⟨g,hg⟩ := translations (b.equivFun.symm n)
  refine ⟨g,?_⟩
  intro v
  let z : I → ℝ := fun i => (n i : ℝ)
  change _ = c (coordPoint b q o (v - z))
  rw [hg,coordPoint,coordPoint,vadd_vadd,map_sub,map_sub,TensorProduct.neg_tmul,
    map_neg,← integral_vector,sub_eq_add_neg,add_comm]

theorem compact_representatives (hq : Function.Surjective q)
    (covers : ∀ x : X, ∃ (g : G) (a : A), g • x = c a)
    (translations : ∀ l : L, ∃ g : G, ∀ a : A, g • c a = c (q ((-1:ℝ) ⊗ₜ[ℤ] l) +ᵥ a))
    (x : X) : ∃ (g : G) (r : Cube I), g • x = c (coordPoint b q o (coord r)) := by
  refine cube_meets (c ∘ coordPoint b q o) ?_ (cube_period b q o c translations) x
  intro y
  obtain ⟨g,a,ha⟩ := covers y
  obtain ⟨v,rfl⟩ := coordPoint_surjective b q o hq a
  exact ⟨g,v,ha⟩

end CuspidalInduction
