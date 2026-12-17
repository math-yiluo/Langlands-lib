import Langlands.Representation.RealReductive.VoganWallPlane

/-! # Nonzero degrees in the anti-fixed wall centralizer -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra ParabolicPair VoganLieResolution Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

namespace VoganLieResolution
variable {V : Type u} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (x : V) (r : ℝ)

/-- The possible degree `r` line in a plane on which `f` squares to four. -/
def planeLine : Submodule ℂ V :=
  if |r| = 2 then ℂ ∙ (f x + (r : ℂ) • x) else ⊥

theorem planeLine_finrank : finrank ℂ (planeLine f x r) ≤ (if |r| = 2 then 1 else 0) := by
  by_cases he : |r| = 2
  · have e : planeLine f x r = ℂ ∙ (f x + (r : ℂ) • x) := by simp only [planeLine,he,↓reduceIte]
    rw [e]
    simp only [he,↓reduceIte]
    by_cases hn : f x + (r : ℂ) • x = 0
    · rw [hn,Submodule.span_zero_singleton]; simp
    · exact (finrank_span_singleton hn).le
  · have e : planeLine f x r = ⊥ := by simp [planeLine,he]
    rw [e]; simp [he]

theorem mem_planeLine (hr : r ≠ 0) (hx : f (f x) = (4 : ℂ) • x) {y : V}
    (he : f y = (r : ℂ) • y) {a b : ℂ} (hy : f y = a • x + b • f x) : y ∈ planeLine f x r := by
  have hr' := Complex.ofReal_ne_zero.mpr hr
  apply (Submodule.smul_mem_iff _ hr').mp
  rw [← he]
  by_cases hz : f y = 0
  · rw [hz]; exact zero_mem _
  have he' : f (f y) = (r : ℂ) • f y := congrArg f he |>.trans (map_smul f _ _)
  have hs : (r : ℂ) ^ 2 = 4 := by
    apply smul_left_injective ℂ hz
    change ((r : ℂ) ^ 2) • f y = (4 : ℂ) • f y
    calc
      _ = f (f (f y)) := by rw [pow_two,mul_smul,he',map_smul,he']
      _ = _ := by rw [hy,map_add,map_smul,map_smul,hx,map_add,map_smul,map_smul,hx,map_smul]; module
  have h2 : |r| = 2 := by
    have h : r ^ 2 = 4 := by exact_mod_cast hs
    nlinarith [sq_abs r,abs_nonneg r]
  simp only [planeLine,h2,↓reduceIte]
  apply (Submodule.smul_mem_iff _ (mul_ne_zero (two_ne_zero' ℂ) hr')).mp
  have e : (2 * (r : ℂ)) • f y = f (f y) + (r : ℂ) • f y := by rw [he',mul_smul,two_smul]
  rw [e,hy,map_add,map_smul,map_smul,hx,← hs]
  exact Submodule.mem_span_singleton.mpr ⟨a + b * (r : ℂ),by module⟩

end VoganLieResolution

namespace VoganRealRootTriple
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)
local notation "L" => R.complexLieAlgebra
local notation "X" => (Complex.I ⊗ₜ[ℝ] D.compactGenerator.val)
local notation "U" => ((1 : ℂ) ⊗ₜ[ℝ] D.noncompactGenerator)

private theorem bracket_square : ⁅X,⁅X,U⁆⁆ = (4 : ℂ) • U := by
  rw [ExtendScalars.bracket_tmul,ExtendScalars.bracket_tmul,mul_one,Complex.I_mul_I,
    bracket_noncompact,lie_smul,bracket_neutral,smul_smul,← TensorProduct.smul_tmul,
    TensorProduct.smul_tmul',Complex.real_smul,smul_eq_mul]
  norm_num

private theorem bracket_tensor (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    (hf : P.HasCompactFixedVector α) {H : P.splitPart} (hh : P.IsGenericWallPoint α H)
    {y : R.lieAlgebra} (hy : y ∈ R.pSpace) (hc : Commute (H : A) (y : A)) (c : ℂ) :
    ∃ a b : ℂ, ⁅X,c ⊗ₜ[ℝ] y⁆ = a • U + b • ⁅X,U⁆ := by
  obtain ⟨a,b,he⟩ := D.bracket_wall hp ha hf hh hy hc
  refine ⟨Complex.I * c * a,c * b,?_⟩
  rw [ExtendScalars.bracket_tmul,ExtendScalars.bracket_tmul,he,TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul,← TensorProduct.smul_tmul,TensorProduct.smul_tmul',
    TensorProduct.smul_tmul',Complex.real_smul,Complex.real_smul,smul_eq_mul,smul_eq_mul]
  congr 2 <;> ring

set_option maxHeartbeats 500000 in
theorem smallKernel (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    (hf : P.HasCompactFixedVector α) : HasSmallKernel (R.compactTmul Complex.I D.compactGenerator) 2 := by
  obtain ⟨H,hh⟩ := exists_genericWallPoint ha.1.1
  let Z : R.lieAlgebra := ⟨H,P.splitPart_le H.property⟩
  have hZ : Z ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq _ H.property)
  let f := LieModule.toEnd ℂ (L) (L) X
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] Z,?_,?_,fun r hr => ⟨planeLine f U r,planeLine_finrank f U r,?_⟩⟩
  · change R.complexLieCartan _ = -_
    rw [R.complexLieCartan_tmul,R.mem_pSpace_iff_lieCartan.mp hZ,TensorProduct.tmul_neg]
  · change ⁅X,(1 : ℂ) ⊗ₜ[ℝ] Z⁆ = 0
    have h : ⁅D.compactGenerator.val,Z⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (D.compactGenerator_commute H hh.1))
    rw [ExtendScalars.bracket_tmul,h,TensorProduct.tmul_zero]
  intro y he hy hc
  obtain ⟨p,q,eq,hp',hq',h1,h2⟩ := minusSpace_centralizer_parts hy hc
  have comm {p : R.lieAlgebra} (h : ⁅Z,p⁆ = 0) : Commute (H : A) (p : A) :=
    sub_eq_zero.mp (congrArg Subtype.val h)
  obtain ⟨a,b,ep⟩ := D.bracket_tensor hp ha hf hh hp' (comm h1) 1
  obtain ⟨c,d,eq'⟩ := D.bracket_tensor hp ha hf hh hq' (comm h2) Complex.I
  apply mem_planeLine f U r hr D.bracket_square he (a := a+c) (b := b+d)
  change ⁅X,y⁆ = (a+c) • U + (b+d) • ⁅X,U⁆
  rw [eq,lie_add X,ep,eq',add_smul,add_smul]
  abel

theorem eigen_re_bound (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    (hf : P.HasCompactFixedVector α) {μ : VoganCompactType.{u,v,w} R}
    (hm : μ.MeetsGradingBound.{0,0}) {y : μ.module.Space} (hy : y ≠ 0) {a : ℂ}
    (he : μ.module.lieAction (R.compactTmul Complex.I D.compactGenerator) y = a • y) : |a.re| ≤ 1 := by
  simpa using hm.abs_eigen_re_le (D.compactGenerator_mem_derived ha.1.1) (by norm_num : (0 : ℝ) ≤ 2)
    (D.smallKernel hp ha hf) hy he

end VoganRealRootTriple
end Langlands.RealReductive
