import Langlands.Analysis.FrechetStageGraph
import Langlands.Endoscopy.GeometricTransfer.ArchLocalization
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Continuity of transfer from regular orbital evaluations -/

noncomputable section
open Langlands.Analysis Langlands.Endoscopy.SimultaneousTransfer
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w w' a b
variable {A : ArchOrbital.{u,v,w}} {B : ArchOrbital.{u,v,w'}}

/-- A countable family of test stages on which each regular orbital integral
is continuous. -/
structure TestStages (A : ArchOrbital.{u,v,w}) extends FrechetStages.{a,u} A.tests.Test where
  orbital : ∀ n i, Continuous (A.tests.orbital i ∘ map n)

namespace TestStages
variable (R : TestStages.{u,v,w,a} A)

/-- Project the stages through the full orbital quotient. -/
def quotient : FrechetStages.{a,u} A.Q where
  E := R.E
  map n := A.proj.comp (R.map n)
  covers x := by
    obtain ⟨f, rfl⟩ := A.proj_surjective x
    obtain ⟨n, g, rfl⟩ := R.covers f
    exact ⟨n, g, rfl⟩

/-- The inductive limit test for maps to a specified target. -/
def FinalTo (Y : Type*) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] : Prop :=
  ∀ T : A.tests.Test →ₗ[ℂ] Y, (∀ n, Continuous (T ∘ R.map n)) → Continuous T

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X]
  [T2Space X] [LocallyConvexSpace ℝ X] [ContinuousSMul ℝ X]

/-- To map a Fréchet space continuously to the quotient, it suffices to test
on any separating collection of regular evaluations. -/
theorem continuous_of_eval (T : X →ₗ[ℂ] A.Q) (J : Set A.tests.Index)
    (sep : ∀ x y, (∀ j : J, A.tests.eval j.val x = A.tests.eval j.val y) → x = y)
    (hT : ∀ j : J, Continuous (A.tests.eval j.val ∘ T)) :
    Continuous T ∧ ∃ n, ∀ x, ∃ f, A.proj (R.map n f) = T x :=
  R.quotient.continuous_of_coordinates T (fun j : J => A.tests.eval j.val) sep hT
    (fun n j => R.orbital n j.val)

theorem continuous_of_all (T : X →ₗ[ℂ] A.Q) (hT : ∀ i, Continuous (A.tests.eval i ∘ T)) :
    Continuous T ∧ ∃ n, ∀ x, ∃ f, A.proj (R.map n f) = T x := by
  refine R.continuous_of_eval T Set.univ ?_ (fun j => hT j.val)
  intro x y h
  obtain ⟨f, rfl⟩ := A.proj_surjective x
  obtain ⟨g, rfl⟩ := A.proj_surjective y
  exact (A.tests.classOf_eq_iff f g).mpr fun i => h ⟨i, Set.mem_univ _⟩

variable (S : TestStages.{u,v,w',b} B) (M : Matching A.tests B.tests)

theorem continuous_row (n : ℕ) (j : M.regular) : Continuous (M.row j ∘ R.map n) := by
  change Continuous (fun x => M.row j (R.map n x))
  simp only [Matching.row, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact continuous_finsetSum _ fun i _ => (R.orbital n i).const_smul (M.coeff j i)

/-- Each fixed source stage transfers continuously and a single target test
stage suffices for all its images. -/
theorem transfer_stage (hd : M.Determines) (T : A.Q →ₗ[ℂ] B.Q) (ht : M.IsTransfer T) (n : ℕ) :
    Continuous (T ∘ R.quotient.map n) ∧
      ∃ m, ∀ x, ∃ g, B.proj (S.map m g) = T (A.proj (R.map n x)) := by
  refine S.continuous_of_eval (T.comp (R.quotient.map n).toLinearMap) M.regular
    (fun _ _ h => hd.eq_of_eval_eq h) ?_
  intro j
  exact (R.continuous_row M n j).congr fun x => (ht (R.map n x) j).symm

include S in
theorem continuous_transfer (hf : R.FinalTo B.Q) (hd : M.Determines)
    (T : A.Q →ₗ[ℂ] B.Q) (ht : M.IsTransfer T) : Continuous T := by
  apply (A.continuous_iff T).mpr
  exact hf (T.comp A.proj.toLinearMap) fun n => (R.transfer_stage S M hd T ht n).1

include S in
theorem unique_continuous_transfer (hf : R.FinalTo B.Q) (hd : M.Determines)
    (he : M.ExistsMatches) : ∃! T : A.Q →L[ℂ] B.Q, M.IsTransfer T.toLinearMap := by
  obtain ⟨T, ht, hu⟩ := transferDescent _ _ M he hd
  refine ⟨⟨T, R.continuous_transfer S M hf hd T ht⟩, ht, fun U hU => ?_⟩
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun (hu U.toLinearMap hU) x

end TestStages
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
