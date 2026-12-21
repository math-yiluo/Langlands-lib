import Langlands.Stabilization.Geometric.Frame

/-! # Frames from pure inner forms and simply connected cocycles -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
universe u

variable {F : Type u} [Field F] [CharZero F]

/-- An inner form with the compatible identification of its simply connected cover. -/
structure PureChart (A : Component F)
    (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)) where
  B : Component F
  e : LocalGroupIso B.G A.G (barSpec F)
  s : LocalGroupIso B.sc A.sc (barSpec F)
  lift : ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ B.sc.X),
    A.project (s.toFun a x) = e.toFun a (B.project x)
  inner : ∀ σ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ B.G.X),
    e.toFun a x = MulAut.conj (A.project (a ≫ p σ)) (e.toFun (a ≫ galArrow σ) x)
  innerSC : ∀ σ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ B.sc.X),
    s.toFun a x = MulAut.conj (a ≫ p σ) (s.toFun (a ≫ galArrow σ) x)

namespace PureChart

variable {A : Component F} {p q : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)}

/-- Compare two coordinate systems for the same group. -/
def compare {G H K : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso H G (barSpec F)) (f : LocalGroupIso K G (barSpec F)) :
    LocalGroupIso K H (barSpec F) where
  toFun a := (f.toFun a).trans (e.toFun a).symm
  naturality t a x := by
    change e.symm.toFun (t ≫ a) (f.toFun (t ≫ a) (t ≫ x)) =
      t ≫ e.symm.toFun a (f.toFun a x)
    rw [f.naturality, e.symm.naturality]

/-- The relative cochain in the target's simply connected group. -/
def relative (C : PureChart A p) (_D : PureChart A q) (σ : Field.absoluteGaloisGroup F) :
    barSpec F ⟶ C.B.sc.X :=
  (C.s.toFun (𝟙 _)).symm (q σ * (p σ)⁻¹)

end PureChart

/-- Assemble the relative comparison maps and cochains, with the K-condition at every index. -/
def PureFrameStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (A : Component F) (I : Type)
    (p : I → Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)),
    (∀ i, Frame.IsCocycle A (p i)) →
    (∀ c, Frame.IsCocycle A c → ∃! i, Frame.SameImage A c (p i)) →
    ∀ C : ∀ i, PureChart A (p i), ∃ f : Frame (fun i => (C i).B),
      (∀ i j, f.ψ i j = PureChart.compare (C i).e (C j).e) ∧
      (∀ i j, f.ψsc i j = PureChart.compare (C i).s (C j).s) ∧
      (∀ i j, f.u i j = (C i).relative (C j)) ∧ f.IsK

/-- Realization of a single simply connected cocycle on the group and on its cover. -/
def RealPureChartStatement : Prop :=
  ∀ (A : Component ℝ) (p : Field.absoluteGaloisGroup ℝ → (barSpec ℝ ⟶ A.sc.X)),
    Frame.IsCocycle A p → Nonempty (PureChart A p)

end Langlands.Endoscopy.MW
