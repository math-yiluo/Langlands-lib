import Langlands.Representation.RealReductive.VoganLieGrading
import Langlands.Representation.RealReductive.VoganMaximalCompactTorus
import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Langlands.Algebra.ReductiveCenterDerived

/-! # Self-adjoint grading directions in the derived algebra -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra
open scoped TensorProduct ComplexConjugate
open private RealReductiveGroup.coefficient_mem_baseChange from
  Langlands.Representation.RealReductive.VoganMaximalCompactTorus
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The real space of self-adjoint elements in the complex derived algebra. -/
def selfAdjointDerived : Submodule ℝ R.complexLieAlgebra :=
  ((derivedSeries ℂ R.complexLieAlgebra 1).toSubmodule.restrictScalars ℝ) ⊓
    LinearMap.ker (R.complexDagger - LinearMap.id)

theorem complexDagger_mem_derived {x : R.complexLieAlgebra} (hd : x ∈ derivedSeries ℂ R.complexLieAlgebra 1) :
    R.complexDagger x ∈ derivedSeries ℂ R.complexLieAlgebra 1 := by
  change x ∈ (⁅(⊤ : LieIdeal ℂ R.complexLieAlgebra), (⊤ : LieIdeal ℂ R.complexLieAlgebra)⁆).toSubmodule at hd
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,_,b,_,rfl⟩ := hz
    rw [R.complexDagger_lie]
    change _ ∈ (⁅(⊤ : LieIdeal ℂ R.complexLieAlgebra), (⊤ : LieIdeal ℂ R.complexLieAlgebra)⁆).toSubmodule
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.subset_span ⟨_,LieSubmodule.mem_top _,_,LieSubmodule.mem_top _,rfl⟩
  | zero => rw [map_zero]; exact LieSubmodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact (derivedSeries ℂ R.complexLieAlgebra 1).add_mem hx hy
  | smul a x _ hx => rw [R.complexDagger_smul]; exact (derivedSeries ℂ R.complexLieAlgebra 1).smul_mem _ hx

variable {H : LieSubalgebra ℂ R.complexLieAlgebra} {X : H} {B : WeightBasis H}

/-- A real grading in the derived algebra of a dagger-stable Cartan is self-adjoint. -/
theorem RealGrading.selfAdjoint (hr : RealGrading B X)
    (hd : (X : R.complexLieAlgebra) ∈ derivedSeries ℂ R.complexLieAlgebra 1) (hs : R.complexDagger X ∈ H) :
    (X : R.complexLieAlgebra) ∈ selfAdjointDerived R := by
  let Y : H := ⟨R.complexDagger X,hs⟩
  have he (a : Fin B.n) : B.w a Y = B.w a X := by
    have hy : ⁅Y.val,B.b a⁆ = B.w a Y • B.b a := (LieModule.mem_weightSpace _ _).mp (B.mem a) Y
    have hx : ⁅X.val,B.b a⁆ = B.w a X • B.b a := (LieModule.mem_weightSpace _ _).mp (B.mem a) X
    have eq := congrArg R.complexDagger hx
    rw [R.complexDagger_lie,R.complexDagger_smul,show conj (B.w a X) = B.w a X by
      exact Complex.ext rfl (by simp [hr a])] at eq
    apply mul_right_cancel₀ (R.complexTraceForm_complexDagger_ne_zero (B.b.ne_zero a))
    change ⁅R.complexDagger X.val,B.b a⁆ = _ at hy
    rw [← smul_eq_mul,← LinearMap.smul_apply,← map_smul,← hy,
      R.complexTraceForm_comm,← R.complexTraceForm_lie_cyclic,eq,map_smul,
      LinearMap.smul_apply,smul_eq_mul,R.complexTraceForm_comm]
  have hc : Y.val - X.val ∈ center ℂ R.complexLieAlgebra := by
    rw [← self_module_ker_eq_center,← ad_ker_eq_self_module_ker,LieHom.mem_ker]
    apply B.b.ext
    intro a
    change ⁅Y.val - X.val,B.b a⁆ = 0
    rw [sub_lie,sub_eq_zero]
    exact ((LieModule.mem_weightSpace _ _).mp (B.mem a) Y).trans
      (by rw [he]; exact ((LieModule.mem_weightSpace _ _).mp (B.mem a) X).symm)
  let _ := R.hasCentralRadical_complexLieAlgebra
  have h := Langlands.Algebra.isCompl_center_derived_of_radical_eq_center
    (HasCentralRadical.radical_eq_center (R := ℂ) (L := R.complexLieAlgebra))
  exact ⟨hd, Submodule.disjoint_def.mp h.disjoint _ hc
    ((derivedSeries ℂ R.complexLieAlgebra 1).toSubmodule.sub_mem (complexDagger_mem_derived R hd) hd)⟩


theorem coefficient_mem_derived (f : ℂ →ₗ[ℝ] ℝ) {x : R.complexLieAlgebra} (hd : x ∈ derivedSeries ℂ R.complexLieAlgebra 1) :
    R.complexLieAlgebraCoefficient f x ∈ derivedSeries ℝ R.lieAlgebra 1 := by
  change x ∈ derivedSeries ℂ (ℂ ⊗[ℝ] R.lieAlgebra) 1 at hd
  rw [derivedSeries_baseChange] at hd
  exact RealReductiveGroup.coefficient_mem_baseChange R (derivedSeries ℝ R.lieAlgebra 1).toSubmodule f hd

end Langlands.RealReductive.VoganLieResolution
