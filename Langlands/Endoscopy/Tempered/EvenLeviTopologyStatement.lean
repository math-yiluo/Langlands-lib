import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof

noncomputable section

namespace Langlands.Endoscopy.Tempered

open EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- The Levi product with the residual group in its p-adic matrix topology. -/
def IsEvenBlockChart {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (s : StandardFlag m d)
    (e : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) ≃ₜ*
      (standardParabolic F s).M) : Prop :=
  ∀ a (h : special (m - s.cuts.last) d) (i j : Index m),
    (e (a, Comparison.specialEquiv _ d h)).val.val.val (coord m i) (coord m j) =
      s.cuts.blockAction a h.val (Pi.single j 1) i

/-- In a split wing the last pair of axes is included in the GL product. -/
def IsEvenWingChart {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks F.Carrier ≃ₜ*
      (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M) : Prop :=
  ∀ a (i j : Index m),
    (e a).val.val.val (coord m i) (coord m j) = c.wingAction r a (Pi.single j 1) i

/-- Continuous Levi coordinates in both descriptions of the connected group. -/
def EvenLeviTopologyStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    (∀ s : StandardFlag m d, s.wing = none ∨ s.cuts.last = m →
      ∃ e, IsEvenBlockChart F s e) ∧
    ∀ (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}),
      ∃ e, IsEvenWingChart F (d := d) c r e

end Langlands.Endoscopy.Tempered
