import Langlands.Endoscopy.Weighted.RegularComparison
import Langlands.Endoscopy.Weighted.EquisingularComparisonProof
import Langlands.Endoscopy.Weighted.RegularNormalizationProof

/-! # The two regular sums in orbital coordinates: proof -/

noncomputable section
open Langlands.LocalField Langlands.CharZeroLocalField Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r

/-- The defining recursion of the stable form, evaluated at one distribution. -/
theorem Tower.s_apply {B : Tests.{u,v}} (E : Tower.{u,v,w} B) (n : E.Node)
    (δ : Module.Dual ℂ B.Q) :
    E.s n δ = (E.data n).average δ -
      ∑ i : E.Proper n, (E.weight n i : ℂ) * E.s (E.child n i) δ := by
  rw [Tower.s]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Stable subtraction on the tower agrees with the scalar recursion: the
central sum formula identifies the auxiliary averages, and the proper children
are compared by induction on the dimension. -/
theorem stableIdentification : StableIdentificationStatement.{u,v,w} := by
  intro B E j V
  suffices h : ∀ d, ∀ n, E.dim n = d → E.s n (B.eval j) = V.H.stable V.raw (V.node n) from
    fun n => h _ n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hn
    rw [Tower.s_apply, V.H.stable_eq,
      centralSum B (E.data n) (V.cells n) (V.disjoint n) _ (V.resolves n), ← V.ordinary n]
    congr 1
    refine Fintype.sum_equiv (V.children n) _ _ fun i => ?_
    rw [← V.child n i, ih _ (hn ▸ E.decreases n i) _ rfl, V.weight n i]
    push_cast
    rfl

namespace RegularData

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- The endoscopic form at a regular evaluation is the endoscopic scalar sum. -/
theorem endoscopic_eval (P : RegularData.{u,v,w,t} F) (j : P.h.regular) :
    P.endoscopic (P.B.eval j.val) = (P.sums j).endoscopic := by
  simp only [RegularData.endoscopic, Tower.rE, RegularSummands.endoscopic,
    endoscopicRegularSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, P.stable j]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [stableIdentification _ P.E j.val (P.scalar j)]

/-- The transferred form at a regular evaluation is the transferred scalar sum. -/
theorem transferred_eval [CharZero F] (P : RegularData.{u,v,w,t} F) (j : P.h.regular) :
    P.transferred (P.B.eval j.val) = (P.sums j).transferred :=
  regularRow.{u,v,v,t} F P.n P.m P.pos P.unit P.θ P.order P.moving P.A P.B P.R P.h P.T
    P.transfer j P.M P.split P.levi (P.Rep j) (P.sums j).δ (P.sums j).connected (P.index j)
    (P.sums j).factor (P.sums j).integral (P.abelian j) (P.contains j) (P.row j) (P.integral j)

end RegularData

/-- Both regular evaluations are their scalar sums, so the regular identity of
the scalar sums gives the identity of the two forms. -/
theorem regularBridge : RegularBridgeStatement.{u,v,w,t,r} := by
  intro F _ _ _ _ _ ι p
  have key : ∀ i (j : (p i).h.regular),
      (p i).endoscopic ((p i).B.eval j.val) = ((p i).sums j).endoscopic ∧
      (p i).transferred ((p i).B.eval j.val) = ((p i).sums j).transferred :=
    fun i j => ⟨(p i).endoscopic_eval j, (p i).transferred_eval j⟩
  exact ⟨key, fun hreg i j => (key i j).1.trans ((hreg i j).trans (key i j).2.symm)⟩

/-- MW II.4.1–5: stable identification and the two regular evaluations. -/
theorem regularSums : RegularSumsStatement.{u,v,w,t,r} :=
  ⟨stableIdentification, regularBridge⟩

end Langlands.Endoscopy.Weighted.Unramified
