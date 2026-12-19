import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell

/-! # Flag stabilizers and Levi products of the matrix model of quasi-split `SO_{2m+2}`

The matrix model `MatrixModel.points m d` of quasi-split `SO_{2m+2}` over a p-adic field is
the special orthogonal group `EvenOrthogonal.special m d` of the rational model, written in the
coordinates `EvenOrthogonal.position`. The comparison statement below makes this precise and
identifies the parabolic `P` and the Levi `M` of `standardParabolic F s` with the stabilizers
`s.connectedP` and `s.connectedM` of the flag `s` and of its opposite flag. The Levi product
statements transport the Library's Levi products of `EvenOrthogonalParabolicStatement` to `M`.
-/

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- The coordinate of the matrix model numbering an index of the rational model: its
`EvenOrthogonal.position`. -/
def coord (m : ℕ) (i : Index m) : Coord m :=
  ⟨position m i, by rcases i with (_ | i) | (_ | i) <;> simp [position, SplitBC.size] <;> omega⟩

/-- The matrix model is the special orthogonal group of the rational model in the coordinates
`coord m`, and the parabolic and Levi subgroups of the standard parabolic of a flag `s` are the
stabilizers `s.connectedP` of the spaces of `s` and `s.connectedM` of the spaces of `s` and of
its opposite flag. -/
def ComparisonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    ∃ e : special m d ≃* points m d,
      (∀ (g : special m d) (i j : Index m),
        (e g).val.val (coord m i) (coord m j) = matrix g.val i j) ∧
      ∀ s : StandardFlag m d,
        (standardParabolic F s).P = (s.connectedP.subgroupOf (special m d)).map e.toMonoidHom ∧
        (standardParabolic F s).M = (s.connectedM.subgroupOf (special m d)).map e.toMonoidHom

/-- Without essential wing, the Levi subgroup of `s` is `∏_{k ∈ c.ends} GL_{width k} ×
SO_{2(m - c.last) + 2}`, acting by `c.blockAction`. -/
def BlockLeviProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d), s.wing = none ∨ s.cuts.last = m →
    ∃ e : (s.cuts.Blocks F.Carrier × special (m - s.cuts.last) d) ≃* (standardParabolic F s).M,
      ∀ a h (i j : Index m),
        (e (a, h)).val.val.val (coord m i) (coord m j) =
          s.cuts.blockAction a h.val (Pi.single j 1) i

/-- With the wing `r`, the Levi subgroup is `∏_{k ∈ c.finish.ends} GL_{width k}`, acting by
`c.wingAction r`. -/
def WingLeviProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ) (c : Cuts m)
    (r : {r : F.Carrier // r ^ 2 = d.val}),
    ∃ e : c.finish.Blocks F.Carrier ≃* (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M,
      ∀ a (i j : Index m),
        (e a).val.val.val (coord m i) (coord m j) = c.wingAction r a (Pi.single j 1) i

/-- The comparison and the two Levi product descriptions together. -/
def LeviHypothesesStatement : Prop :=
  ComparisonStatement.{u} ∧ BlockLeviProductStatement.{u} ∧ WingLeviProductStatement.{u}

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
