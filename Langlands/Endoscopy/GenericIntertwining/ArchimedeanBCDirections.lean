import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCVolume

/-! # Complete symplectic and odd orthogonal flags at the pinned lifts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SmoothModel SelfDualBlocks ClassicalTits
open scoped _root_.Matrix

variable {K : Type*} [RCLike K]

namespace FlagPair

variable {N : ℕ} [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  (P : FlagPair R completeLabel) {w : WeylLift P.pair P.pair}
  {p : Equiv.Perm (Fin N)} {c : Fin N → Kˣ} (hm : R.toUnits w.rep = monomial p c)

include hm in
theorem monomial_split (H : P.pair.splitPart) (i : Fin N) :
    (w.split H).val i i = H.val (p i) (p i) := by
  let X := w.split H
  have he : R.ad w.rep X.val = H.val := by
    dsimp only [X]
    rw [w.split_eq_ad,R.ad_ad_inv]
  rw [R.ad_apply,hm] at he
  have he' : H.val * (monomial p c).val = (monomial p c).val * X.val := by
    rw [← he, mul_assoc,Units.inv_mul,mul_one]
  have e := congrArg (fun A : Matrix (Fin N) (Fin N) K => A (p i) i) he'
  have d := P.scalar_of_injective completeLabel_strictMono.injective
  rw [← (d H.val H.property).1.diagonal_diag, ← (d X.val X.property).1.diagonal_diag,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diag_apply,Matrix.diag_apply,
    mul_comm (H.val (p i) (p i)),monomial_apply,ite_eq_left rfl] at e
  exact (mul_left_cancel₀ (c i).ne_zero e).symm

include hm in
theorem monomial_positive {i j : Fin N} (hr : P.pair.IsRoot (P.entryWeight i j)) :
    P.pair.rootRay (P.entryWeight i j) ∈ w.positiveDirections ↔ p i < p j := by
  rw [WeylLift.mem_positiveDirections _ hr,P.entryWeight_apply,P.monomial_split hm,P.monomial_split hm]
  change 0 < P.entryWeight (p i) (p j) P.pair.regularElement ↔ _
  rw [P.entryWeight_regular,sub_pos,Int.cast_lt,completeLabel_strictMono.lt_iff_lt]

include hm in
theorem monomial_chamber (hd : R.dagger = AlgebraInvolution.ofStar)
    (δ : Module.Dual ℝ P.pair.splitPart) :
    δ ∈ w.positiveDirections ↔ ∃ i j, P.pair.IsRoot (P.entryWeight i j) ∧
      P.pair.rootRay (P.entryWeight i j) = δ ∧ p i < p j := by
  constructor
  · intro h
    obtain ⟨α,hα,rfl⟩ := h.1
    obtain ⟨i,j,_,rfl⟩ := P.root_eq_entryWeight hd hα
    exact ⟨i,j,hα,rfl,(P.monomial_positive hm hα).mp h⟩
  · rintro ⟨i,j,hr,rfl,h⟩
    exact (P.monomial_positive hm hr).mpr h

include hm in
theorem monomial_compact (hd : R.dagger = AlgebraInvolution.ofStar) (hs : ∀ i, c i = 1 ∨ c i = -1) :
    w.rep ∈ R.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self,hd,hm]
  change (monomial p c).valᴴ * (monomial p c).val = 1
  rw [signed_unitary p c hs, Units.inv_mul]

end FlagPair

open BC.Transporter

variable {n : ℕ} (b : SplitBC.Family) (K : Type*) [RCLike K]

/-- Index permutation in the defining representation, on both wings and the middle line. -/
def bcPermutation (a : Signed n) : Equiv.Perm (SplitBC.Index b n) := by
  cases b
  · exact perm (not_linear .sp) a
  · exact perm (not_linear .oddSO) a

def bcCoefficients (a : Signed n) : SplitBC.Index b n → Kˣ := by
  cases b
  · exact scalar K .symplectic a
  · exact scalar K .odd a

theorem bcTits_monomial (a : Signed n) :
    (bcTits b K a).val = monomial (bcPermutation b a) (bcCoefficients b K a) := by
  cases b <;> rfl

variable [IsModuleTopology ℝ (SplitBC.Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat b n K)).IsPositive)

/-- Every signed permutation normalizes the diagonal Levi of the complete B or C flag. -/
def bcCompleteLift (a : Signed n) :
    WeylLift (bcComplete b n K hp).pair (bcComplete b n K hp).pair :=
  let h := (bcComplete b n K hp).scalar_of_injective completeLabel_strictMono.injective
  basedLift h h (complete_based (bcPermutation b a)) (g := bcTits b K a)
    (c := bcCoefficients b K a) (bcTits_monomial b K a)

@[simp] theorem bcCompleteLift_rep (a : Signed n) : (bcCompleteLift b K hp a).rep = bcTits b K a := rfl

theorem bcComplete_chamber (a : Signed n) (δ : Module.Dual ℝ (bcComplete b n K hp).pair.splitPart) :
    δ ∈ (bcCompleteLift b K hp a).positiveDirections ↔
      let P := bcComplete b n K hp
      ∃ i j, P.pair.IsRoot (P.entryWeight i j) ∧ P.pair.rootRay (P.entryWeight i j) = δ ∧
        bcPermutation b a i < bcPermutation b a j :=
  (bcComplete b n K hp).monomial_chamber (w := bcCompleteLift b K hp a)
    (p := bcPermutation b a) (c := bcCoefficients b K a) (bcTits_monomial b K a) rfl δ

theorem spComplete_compact [IsModuleTopology ℝ (SplitBC.Mat .sp n K)]
    (hs : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat .sp n K)).IsPositive)
    (a : Signed n) : (bcCompleteLift .sp K hs a).rep ∈ (bcGroup .sp n K hs).maximalCompact := by
  refine (bcComplete .sp n K hs).monomial_compact (w := bcCompleteLift .sp K hs a)
    (p := bcPermutation .sp a) (c := bcCoefficients .sp K a) (bcTits_monomial .sp K a) rfl ?_
  intro i
  have h := MatrixFrame.coeff_sq K a (k := .symplectic) (by decide) i
  exact (sq_eq_one_iff.mp h).imp Units.ext Units.ext

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
