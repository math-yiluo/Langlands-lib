import Langlands.Endoscopy.Tempered.SplitBCSignedLiftStatement
import Langlands.Endoscopy.Tempered.EvenLeviTopologyStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- The residual action is conjugation by the distinguished reflection
exactly in the odd parity case. -/
def evenResidualAction {F : Type u} [Field F] {m : ℕ} {d : Fˣ}
    (t : ZMod 2) : MulAut (special m d) :=
  action m d (if t = 0 then 1 else -1)

def IsEvenBlockLift {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (s : StandardFlag m d)
    (e : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃ₜ*
      (standardParabolic F s).M) (D : SignedBlocks s.cuts.width)
    (w : Lift (standardParabolic F s) (standardParabolic F s)) : Prop :=
  ∀ a (h : special (m - s.cuts.last) d),
    w.levi (e (a, Comparison.specialEquiv _ d h)) =
      e (D.act a, Comparison.specialEquiv _ d (evenResidualAction D.parity h))

def IsEvenWingLift {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M)
    (D : SignedBlocks c.finish.width)
    (w : Lift (standardParabolic F (⟨c, some r⟩ : StandardFlag m d))
      (standardParabolic F (⟨c, some r⟩ : StandardFlag m d))) : Prop :=
  ∀ a, w.levi (e a) = e (D.act a)

/-- Lifts inside the connected group, including the determinant constraint
when there is no residual orthogonal factor. -/
def EvenSignedLiftStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    (∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
      ∀ e, IsEvenBlockChart F s e → ∀ D : SignedBlocks s.cuts.width,
        ∃ w, IsEvenBlockLift F s e D w) ∧
    ∀ (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}),
      ∀ e, IsEvenWingChart F (d := d) c r e → ∀ D : SignedBlocks c.finish.width,
        (∃ w, IsEvenWingLift F (d := d) c r e D w) ↔ D.parity = 0

end Langlands.Endoscopy.Tempered
