import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLaws
import Langlands.Stabilization.Local.Weighted.WeightedQuotient

/-! # Intermediate Levi contributions in the endoscopic expansion -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y a b

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {T : Type a}

/-- The stable distribution induced from the source fibre to the parameter `i`
of the intermediate Levi. -/
def EndoscopicRow.induce {X : CoefficientTransfer p L F I K} {N : ℕ}
    (R : EndoscopicRow.{u,v,w,x,y} X N) (i : R.U) :
    (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (R.r' i)) →ₗ[ℂ] Dist (R.E i).target :=
  evaluateQuotient (orbitalTest X.p' (R.r' i)) ∘ₗ stableInclusion X.p' X.s (R.r' i)

/-- One intermediate Levi in II.3.9. `π` identifies the projected elliptic
parameter when there is one. `P` gives the smaller stable integrals in the
ambient targets and is used only on the corresponding fibres of `π`. -/
structure EndoscopicLevi (X : CoefficientTransfer p L F I K) (N : ℕ)
    (E : T → WeightedTransfer B W) where
  R : EndoscopicRow.{u,v,w,x,y} X N
  π : T → Option R.U
  index_ne : ∀ i, matrixCenterIndex (R.E i).datum ≠ 0
  V : ∀ i, Submodule ℂ (Dist (R.E i).target)
  induced : ∀ i q, R.induce i q ∈ V i
  P : ∀ i, ∀ t, Dist (R.E i).target →ₗ[ℂ] Dist (E t).target

namespace EndoscopicLevi

variable {X : CoefficientTransfer p L F I K} {N : ℕ} {E : T → WeightedTransfer B W}
  (D : EndoscopicLevi.{u,v,w,x,y,a} X N E)

/-- Evaluation of a smaller stable integral at the transferred test. -/
def v (i : D.R.U) (t : T) (f : B.Q) :
    Module.Dual ℂ (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (D.R.r' i)) :=
  Module.Dual.eval ℂ (E t).target.Q ((E t).transfer f) ∘ₗ D.P i t ∘ₗ D.R.induce i

/-- All the lattice terms belonging to this Levi in the smaller stable expansion. -/
def stableSum (t : T) (δ : stableFibre X.p' X.s) (f : B.Q) : Germ (atOne F K) ℂ :=
  (D.π t).elim 0 fun i => ∑ J' ∈ classes (D.R.S' i) D.R.n, D.R.stableValue i J' δ (D.v i t f)

/-- Projection onto intermediate parameters for the centre-index identity.
The extra value `none` contributes zero. -/
def projection {H : Type b} (rows : H → EndoscopicLevi.{u,v,w,x,y,a} X N E) :
    LeviProjection H T (fun l => Option (rows l).R.U) where
  project l := (rows l).π
  ambientElliptic t := (E t).datum.IsElliptic
  ambientIndex t := matrixCenterIndex (E t).datum
  leviElliptic l i := i.elim False fun j => ((rows l).R.E j).datum.IsElliptic
  leviIndex l i := i.elim 1 fun j => matrixCenterIndex ((rows l).R.E j).datum

variable [Fintype T]

/-- The sum over the ambient lifts of a fixed intermediate parameter. -/
def individual (i : D.R.U) : Dist (D.R.E i).target →ₗ[ℂ] Dist B :=
  endoscopicWeighted E (matrixCenterIndex (D.R.E i).datum)
    (fun t => if D.π t = some i then D.P i t else 0)

/-- The vanishing condition of II.1.15 on the chosen distribution spaces. -/
def Factors : Prop :=
  LinearMap.ker (leviTransferSum D.R.E D.V) ≤ LinearMap.ker (weightedFamilySum D.R.E D.V D.individual)

/-- Endoscopic weighted integral applied after induction and evaluated at `f`.
Under `Factors` its values on transferred families are independent of the
extension used in `endoscopicIntegral`. -/
def w (f : B.Q) : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p D.R.r) :=
  Module.Dual.eval ℂ B.Q f ∘ₗ endoscopicIntegral D.R.E D.V D.individual ∘ₗ
    evaluateQuotient (orbitalTest p D.R.r)

end EndoscopicLevi
end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLevi
#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLevi.w
