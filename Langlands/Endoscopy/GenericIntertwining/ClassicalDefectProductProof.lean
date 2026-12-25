import Langlands.Endoscopy.GenericIntertwining.ClassicalDefectProductStatement
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnProof
import Langlands.Endoscopy.GenericIntertwining.PadicClassicalProof

/-! # Products of normalized Weyl operators with the central character tested at the defect -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar Aubert.General

universe u v l g d i r t x w

namespace LiftProduct

/-- AGIKMS, Lemma A.6.1, with the central character compared with the
parameter only at the cocharacter `C.x` of the lift product: if the
correction `p.z⁻¹` squares to `1` and acts on `π` by the scalar of `C` at
`C.x`, the compatible factors give the left cocycle. -/
theorem leftCocycle_of_compatible {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {c : Lift D F} (p : LiftProduct a b c)
    {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M} {Q'' : LeviParabolic F.M}
    (h₁ : a.Transports Q Q') (h₂ : b.Transports Q' Q'') (h : c.Transports Q Q'')
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    {I : Type i} {R : Type r} {T : Type t} {X : Type x} {W : Type w}
    [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup W]
    (A : Factors I R W) (C : Comparison I T X W) (hc : Compatible A C)
    (hz : p.z⁻¹ ^ 2 = 1)
    (hπ : ∀ v : V, π p.z⁻¹ v = ((C.character C.x).toMul : ℂ) • v) :
    p.LeftCocycle h₁ h₂ h π A.first A.second A.direct := by
  apply p.leftCocycle_of_scalar π h₁ h₂ h (by decide : 2 ≠ 0) hz
  intro v
  rw [hπ, ← mul_smul, ← Units.val_mul, ← Units.val_mul, liftScalar A C hc]

end LiftProduct

/-- AGIKMS v3, Proposition 1.7.2 for p-adic classical groups at one
parameter, with the central character of `π` tested only at the defect
cocharacter `x` of the weight path. -/
theorem classicalDefectProduct : ClassicalDefectProductStatement.{u, v, l, g, d} := by
  classical
  intro p _ F e ε hε E ψ μ w hw Φ k n L M N hL a b P x c A R hP hR J K _ _ G _ _ _ _
    U D D' D'' h r s t q V _ _ π Rπ Rπ' hπ hmult hconj B
  obtain ⟨H, C, hx, hemb, ht, hfac⟩ := J.realize μ h.2.1 hL hP hR
  have hq : q.x = x := Subtype.ext (q.sum_eq.trans hP.defect_eq.symm)
  have hi : q.p.z⁻¹ = Frame.eval h x (-1) := by rw [q.inv_eq, hq]
  have hs : q.p.z⁻¹ ^ 2 = 1 := by rw [inv_pow, q.square, inv_one]
  have hcoc := q.p.leftCocycle_of_compatible q.p.transports_pullback s.transports_pullback
    t.transports_pullback π (H.factors e ε hε μ Φ) C.comparison (C.compatible e ε hε μ hw Φ) hs
    (by
      intro v
      rw [hi, hπ v]
      change _ = ((C.torus (C.embed C.x)).toMul : ℂ) • v
      rw [ht, hemb, hx]
      rfl)
  rw [hfac] at hcoc
  exact normalizedProductOn q.p π Rπ Rπ' B.first B.second B.direct hmult hconj hcoc

end Langlands.Endoscopy.GenericIntertwining
