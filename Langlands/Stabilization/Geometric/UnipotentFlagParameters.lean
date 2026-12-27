import Langlands.Stabilization.Geometric.UnipotentLeviParameters

/-! Positions and stable labels in the sum over flags. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}
    {R : StableLevel A p S}

namespace StableLevel.Sources

variable (N : R.Sources)

theorem residual_ext {a b : N.ResidualParameter} (he : a.val.1 = b.val.1)
    (hd : a.val.2.stableLabel.coordinate = b.val.2.stableLabel.coordinate) : a = b := by
  apply Subtype.ext
  apply N.parameter_ext _ hd
  refine Sigma.ext he ?_
  change HEq a.val.2.datum b.val.2.datum
  rw [a.property,b.property]
  generalize a.val.1 = M at he ⊢
  generalize b.val.1 = N at he ⊢
  subst N
  rfl

theorem residual_label (a : N.ResidualParameter) :
    N.indexLabel (N.residualParameters.symm a).val = a.val.2.stableLabel := N.label_at a.val

theorem residual_orders (a : N.ResidualParameter) :
    R.indexOrders (N.residualParameters.symm a).val = R.ordersAt a.val.1 := N.orders_at a.val

end StableLevel.Sources

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- The ambient datum, including the distinguished one, and a Levi in it. -/
abbrev FlagPosition := (Σ e, WithTop (K e).L.Index) ⊕ WithTop R.L.Index

def flagOrdersAt : H.FlagPosition R K → ℕ × ℕ
  | .inl ⟨e,i⟩ => (K e).ordersAt i
  | .inr i => R.ordersAt i

def flagWeightAt : H.FlagPosition R K → ℚ
  | .inl ⟨e,_⟩ => (A.C.proper.aux e).weight
  | .inr _ => 1

namespace Sources

variable {H R K} (L : H.Sources R K)

abbrev FlagParameter := (Σ e, (L.aux e).ResidualParameter) ⊕
  {_a : L.base.ResidualParameter // A.G.toMultipleGroup.IsQuasiSplit}

def flagParameters : H.FlagIndex R K ≃ L.FlagParameter :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun e => (L.aux e).residualParameters)
    (L.base.residualParameters.subtypeEquiv fun _ => Iff.rfl)

def position : L.FlagParameter → H.FlagPosition R K
  | .inl ⟨e,a⟩ => .inl ⟨e,a.val.1⟩
  | .inr a => .inr a.val.val.1

def stableLabel : L.FlagParameter → StableLeviLabel.{u,v,w,r} F S
  | .inl ⟨_,a⟩ => a.val.2.stableLabel
  | .inr a => a.val.val.2.stableLabel

theorem flag_ext {a b : L.FlagParameter} (he : L.position a = L.position b)
    (hd : (L.stableLabel a).coordinate = (L.stableLabel b).coordinate) : a = b := by
  rcases a with ⟨e,a⟩ | a <;> rcases b with ⟨e',b⟩ | b
  · have eq := Sigma.mk.inj (Sum.inl.inj he)
    obtain rfl : e = e' := eq.1
    have h := (L.aux e).residual_ext (a := a) (b := b) (eq_of_heq eq.2) hd
    rw [h]
  · cases he
  · cases he
  · exact congrArg Sum.inr (Subtype.ext (L.base.residual_ext (Sum.inr.inj he) hd))

theorem label_at (a : L.FlagParameter) : L.indexLabel (L.flagParameters.symm a) = L.stableLabel a := by
  rcases a with ⟨e,a⟩ | a
  · exact (L.aux e).residual_label a
  · exact L.base.residual_label a.val

theorem orders_at (a : L.FlagParameter) :
    H.indexOrders R K (L.flagParameters.symm a) = H.flagOrdersAt R K (L.position a) := by
  rcases a with ⟨e,a⟩ | a
  · exact (L.aux e).residual_orders a
  · exact L.base.residual_orders a.val

theorem weight_at (a : L.FlagParameter) :
    H.indexWeight R K (L.flagParameters.symm a) = H.flagWeightAt R K (L.position a) := by
  rcases a with ⟨e,a⟩ | a <;> rfl

end Sources
end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
