import Langlands.Stabilization.Geometric.UnipotentSourceParameters
import Langlands.Stabilization.Geometric.UnipotentSystemExpansion

/-! Levi and datum coordinates for the enlarged stable labels. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}

namespace StableLevel

variable (R : StableLevel A p S)

def partAt : ∀ M, (R.L.groupAt M).ζ.Part S :=
  WithTop.recTopCoe R.Q.full R.Q.sub

theorem partAt_unipotent : ∀ M, (R.L.groupAt M).ζ.IsUnipotentPart S (R.partAt M) :=
  WithTop.recTopCoe R.Q.full_unip R.Q.sub_unip

/-- A position fixes the Levi and whether the summand uses the group
itself or a specific proper endoscopic datum. -/
abbrev Position := Σ M, Option (R.X.atLevi M).C.proper.reps.Index

def ordersAt (M : WithTop R.L.Index) : ℕ × ℕ :=
  (WithTop.recTopCoe R.W.ambient R.W.levi M,R.W.ambient)

def positionWeight (z : R.Position) : ℂ :=
  z.2.elim 1 fun e => ((R.X.atLevi z.1).C.proper.aux e).weight

def atLeviEquiv : R.SourceIndex ≃ Σ M, (R.X.atLevi M).SourceIndex (R.partAt M) where
  toFun
    | .inl a => ⟨⊤,a⟩
    | .inr ⟨i,a⟩ => ⟨↑i,a⟩
  invFun a := (show ∀ M, (R.X.atLevi M).SourceIndex (R.partAt M) → R.SourceIndex from
    WithTop.recTopCoe Sum.inl (fun i x => .inr ⟨i,x⟩)) a.1 a.2
  left_inv a := by rcases a with a | ⟨i,a⟩ <;> rfl
  right_inv a := by rcases a with ⟨_|i,a⟩ <;> rfl

namespace Sources

variable {R} (L : R.Sources)

def lowerAt : ∀ M, (R.X.atLevi M).atLevel.LowerFamilies := WithTop.recTopCoe L.full L.sub

abbrev Parameter := Σ M, (R.X.atLevi M).Parameter (L.lowerAt M) (R.partAt M)

def position (a : L.Parameter) : R.Position := ⟨a.1,a.2.datum⟩

def parameters : R.SourceIndex ≃ L.Parameter :=
  R.atLeviEquiv.trans (Equiv.sigmaCongrRight fun M =>
    (R.X.atLevi M).sourceEquiv (L.lowerAt M) (R.partAt_unipotent M))

theorem parameters_label (x : R.SourceIndex) : (L.parameters x).2.stableLabel = L.indexLabel x := by
  rcases x with a | ⟨i,a⟩
  · exact R.X.full.parameter_label L.full a
  · exact (R.X.sub i).parameter_label (L.sub i) a

theorem parameters_residual (x : R.SourceIndex) : R.IsResidual x ↔ (L.parameters x).2.datum = none := by
  rcases x with (a | a) | ⟨i,a | a⟩
  · exact iff_of_false (fun h => by cases h) (fun h => by cases h)
  · exact iff_of_true rfl rfl
  · exact iff_of_false (fun h => by cases h) (fun h => by cases h)
  · exact iff_of_true rfl rfl

abbrev ResidualParameter := {a : L.Parameter // a.2.datum = none}

def residualParameters : R.ResidualIndex ≃ L.ResidualParameter :=
  L.parameters.subtypeEquiv L.parameters_residual

/-- The coordinate of the stable label distinguishes parameters in a
fixed position. This uses the stable label before taking the transfer image. -/
theorem parameter_ext {a b : L.Parameter} (he : L.position a = L.position b)
    (hd : a.2.stableLabel.coordinate = b.2.stableLabel.coordinate) : a = b := by
  rcases a with ⟨M,a⟩
  rcases b with ⟨N,b⟩
  obtain rfl : M = N := (Sigma.mk.inj he).1
  exact congrArg (Sigma.mk M) (Enlargement.Parameter.ext
    (eq_of_heq (Sigma.mk.inj he).2) (Sigma.mk.inj hd).2)

theorem label_at (a : L.Parameter) : L.indexLabel (L.parameters.symm a) = a.2.stableLabel := by
  rw [← L.parameters_label,L.parameters.apply_symm_apply]

theorem orders_at (a : L.Parameter) : R.indexOrders (L.parameters.symm a) = R.ordersAt a.1 := by
  obtain ⟨x,rfl⟩ := L.parameters.surjective a
  rw [L.parameters.symm_apply_apply]
  rcases x with x | ⟨i,x⟩ <;> rfl

theorem weight_at (a : L.Parameter) :
    R.indexWeight (L.parameters.symm a) = R.positionWeight (L.position a) := by
  obtain ⟨x,rfl⟩ := L.parameters.surjective a
  rw [L.parameters.symm_apply_apply]
  rcases x with (x | j) | ⟨i,x | j⟩ <;> rfl

end Sources
end StableLevel
end Langlands.Stabilization.Geometric.CoefficientCase
