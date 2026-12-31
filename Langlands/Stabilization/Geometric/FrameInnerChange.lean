import Langlands.Stabilization.Geometric.Frame

/-! # Prescribing an inner change of a frame comparison -/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

universe u
namespace Langlands.Stabilization.Geometric

/-- Between distinct components of a K-family, any geometric inner change
of the comparison occurs in the given class of frames. -/
def FrameInnerChangeStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] (G : MultipleGroup k), G.IsK →
    ∀ q ∈ G.frames, ∀ i j : G.Index, i ≠ j → ∀ g : barSpec k ⟶ (G.component j).G.X,
      ∃ f ∈ G.frames, ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ barSpec k)
        (x : T ⟶ (G.component i).G.X),
        (f.ψ j i).toFun a x = MulAut.conj (a ≫ g) ((q.ψ j i).toFun a x)

end Langlands.Stabilization.Geometric
