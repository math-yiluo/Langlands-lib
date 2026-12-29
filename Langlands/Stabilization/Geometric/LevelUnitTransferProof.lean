import Langlands.Stabilization.Geometric.LevelUnitTransfer

/-! # The unit and the vanishing for newly appearing auxiliary data -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

theorem levelUnitTransfer : LevelUnitTransferStatement.{u,v,w,r} := by
  intro h8 F _ _ _ A S Y u f g X T hm hg
  have row (R : X.GroupRow) := h8 X R.p R.m R.e R.unique R.weight R.inner R.localModel
  constructor
  · intro e x
    rcases T.support e x with ⟨d, hd, l, hl, hprod⟩ | ⟨h₁, h₂⟩
    · let B := T.rows e
      have hval : Y.I.stableOrbital (B.ell l) u = (T.Q e).I.stableOrbital l (T.Q e).unit := by
        exact (B.source ⟨l, hl⟩).trans ((row B.R (B.classes ⟨l, hl⟩)).trans
          ((ite_eq_left B.good).trans (B.target ⟨l, hl⟩).symm))
      obtain ⟨x, hx⟩ := x
      change (T.Q e).I.productE d l = x at hprod
      subst x
      have hd' := (hm e).2 f (g e) (hg e) ⟨d, hd⟩
      rw [B.image ⟨d, hd⟩ ⟨l, hl⟩ hx]
      rw [(T.Q e).I.productE_apply]
      cases h : (A.C.proper.aux e).image ⟨d, hd⟩ with
      | none =>
        rw [h] at hd'
        rw [show (A.C.proper.aux e).basis.endoscopic d (g e) = 0 from hd', zero_mul]
        rfl
      | some a =>
        rw [h] at hd'
        change _ = Y.D.endoscopic (Y.I.productE a (B.ell l)) (Y.P.tensor f u)
        rw [Y.I.productE_apply, hval]
        exact congrArg (· * _) hd'
    · exact h₁.trans h₂.symm
  intro e he x
  cases h : (Y.C.proper.aux e).image x with
  | none => rfl
  | some a =>
    change Y.D.endoscopic a (Y.P.tensor f u) = 0
    obtain ⟨h₁, h₂⟩ := T.excluded e he x a h
    by_cases hp : ∃ d l, Y.I.productE d l = a
    · obtain ⟨d, l, rfl⟩ := hp
      obtain ⟨R, hR, l', hl⟩ := h₂ d l rfl
      have hz : Y.I.stableOrbital l u = 0 :=
        hl.trans ((row R l').trans (ite_eq_right hR))
      rw [Y.I.productE_apply, hz, mul_zero]
    exact h₁ fun d l hd => hp ⟨d, l, hd⟩

end Langlands.Stabilization.Geometric
