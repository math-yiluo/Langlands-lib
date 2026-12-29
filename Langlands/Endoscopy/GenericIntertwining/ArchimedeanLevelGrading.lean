import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonalTrace

/-! # Spectral arguments of classical weights along a Weyl path -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n}

/-- Evaluation of weights on a finite complex combination of central cocharacters. -/
def weightShift (z : L.splitCenter →₀ ℂ) : Weight n →+ ℂ where
  toFun β := ∑ y ∈ z.support, z y * (β y.val : ℂ)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]

theorem weightShift_restrict (z : L.splitCenter →₀ ℂ) (x : Lattice n) :
    weightShift z (restrict L x) =
      ∑ y ∈ z.support, z y * (dotProduct x y.val : ℤ) := by
  exact Finset.sum_congr rfl fun y _ => by rw [restrict_eval x y.val y.property]

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R}

namespace SplitMatrices

variable (h : SplitMatrices L S) (e : ℝˣ) (z : L.splitCenter →₀ ℂ)

/-- The inducing parameter in the analytic split dual, with absolute value exponent `e`. -/
def twist : S.ComplexDual :=
  ∑ y ∈ z.support, z y • RootSpectrum.traceTwist S (diagonalScale κ K n e) (h.eval y.val)

theorem twist_apply (X : S.splitPart) :
    h.twist e z X = ∑ y ∈ z.support,
      z y * RootSpectrum.traceTwist S (diagonalScale κ K n e) (h.eval y.val) X := by
  let E : S.ComplexDual →ₗ[ℂ] ℂ := ⟨⟨fun ν => ν X, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change E (h.twist e z) = _
  rw [twist, map_sum]
  exact Finset.sum_congr rfl fun y _ => rfl

theorem twist_eval (x : L.splitCenter) :
    h.twist e z (h.eval x.val) = (e.val : ℂ) * weightShift z (restrict L x.val) := by
  rw [h.twist_apply, weightShift_restrict, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h.traceTwist_eval e y.property x.property, dotProduct_comm, mul_left_comm]

end SplitMatrices

namespace RootModel

variable {p q : Signed n} {a : WeylLift S U} {b : WeylLift U V}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  (h : RootModel L S) (hm : AtLevel M U) (hn : AtLevel N V)
  (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (ha' : ActsOnCenter L p (R.toUnits a.rep).val)
  (hb' : ActsOnCenter M q (R.toUnits b.rep).val)
  (e : ℝˣ)

/-- The grading determined by the three regular levels and the field exponent. -/
def levelGrading : RelativeGrading (atLift a ha) ((atLift a ha).follow b hb) P :=
  h.grading hm hn hP hL hM hN ha hb ha' hb' (levelDegree L)
    (RootSpectrum.traceScale S (diagonalScale κ K n e))

local notation "D" => h.levelGrading hm hn hP hL hM hN ha hb ha' hb' e

theorem levelGrading_axis (B : Weight n → WallBlock) (z : L.splitCenter →₀ ℂ)
    {β : Weight n} (hβ : β ∈ P.support) :
    (((D).degree β).val : ℂ) * h.matrices.twist e z (((D).spectrum B).axis ((D).weights.dir β)) =
      weightShift z β := by
  rw [Path.support, hP.first] at hβ
  rw [h.matrices.twist_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm]
  exact congrArg (z y * ·) (h.readsRoots.levelDegree_axis hL (h.regular hL) hβ
    (diagonalScale κ K n e) ((D).weights.spectrum (fun γ => ((D).degree γ, B γ))) y.property)

theorem levelGrading_axisAt (B : Weight n → WallBlock) (z : L.splitCenter →₀ ℂ)
    (i : CompactLabel S) {β : Weight n} (hβ : β ∈ P.support) :
    (((D).degree β).val : ℂ) * i.lift.parameter (h.matrices.twist e z)
      (((D).spectrum B).axisAt i ((D).weights.dir β)) = weightShift z β := by
  change _ * h.matrices.twist e z (i.lift.split (i.lift.split.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact h.levelGrading_axis hm hn hP hL hM hN ha hb ha' hb' e B z hβ

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
