import Langlands.Endoscopy.Classification.SwapPrincipal

/-! # Principal matching along the coordinate change of a GL transport -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
universe u v w i g r o a b d

/-- A GL transport from the key `y` to the key `x` identifies the twisted GL
groups by `Y.changeGL : (D.gl x).glGroup.X ≃ₜ* (D.gl y).glGroup.X`. Suppose
that the principal matching relations at both keys are presented by rational
orbital rows, that every row at `x` is the change of a row at `y` along
`Y.changeGL.symm` and the identification of the identity components given by
the equality of groups `hg`, and that `Y.changeGL` carries the Haar measure at
`x` to that at `y`. Then a principal matching pair `(f, t)` at `y` gives the
matching pair `(f ∘ Y.changeGL, t)` at `x`. This is the matching half of the
change of key in AGIKMS Lemma 4.4.4 (1). -/
def TransportMatchingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H)
    (hg : (B.P y).group = (B.P x).group)
    (he : ∀ z, Y.changeGL.symm ((D.gl y).twist z) = (D.gl x).twist (Y.changeGL.symm z))
    (rows : D.PrincipalRows y) (rows' : D.PrincipalRows x),
    D.PresentsRows y rows → D.PresentsRows x rows' →
    (∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change Y.changeGL.symm he (connectedMap (B := B) hg) S)) →
    Y.SameHaar →
    ∀ f (t : B.S.ConnectedTest (B.P y).group) (t' : B.S.ConnectedTest (B.P x).group),
      HEq t t' → (D.L y).matching (D.L y).principal f t →
      (D.L x).matching (D.L x).principal
        (Hecke.TestFunction.pullback Y.changeGL.toHomeomorph f) t'

end Langlands.Endoscopy.CoTempered
