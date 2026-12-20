import Langlands.Endoscopy.CoTempered.GoodPart

/-! # Marked summands in a square of parabolic inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a

/-- The two iterated inductions have equal classes. Start at a single smaller
inducing representation. On one route induce vertically to `T`, then by `H`.
On the other route take the summands `s` first and induce each by `I`. -/
structure InductionSquare {A C G ι : Type*} [Fintype ι] (T : A →₀ ℂ)
    (H : A → G →₀ ℂ) (s : ι → C) (I : C → G →₀ ℂ) : Prop where
  vertical : ∀ x, ∃ n : ℕ, T x = n
  horizontal : ∀ x y, ∃ n : ℕ, H x y = n
  exchange : ∑ x ∈ T.support, T x • H x = ∑ j, I (s j)

/-- Existence of a summand on the smaller side for the specified source on
the inducing side. Pairing compatibility is needed only on the ambient edge. -/
def GoodPartSquareStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x y : Key K} {p : B.Presentation x} {q : B.Presentation y}
    {N : p.Counts} {M : q.Counts}, R.Realizes p N → R.Realizes q M →
    ∀ (H : (B.group p.residual).Irr.{g,r} → (B.group x).Irr.{g,r} →₀ ℂ)
      (I : (B.group y).Irr.{g,r} → (B.group x).Irr.{g,r} →₀ ℂ),
      (∀ c : p.Class, H c.val = ∑ t, Finsupp.single (N.label c.val t) 1) →
      (∀ j k, I ((B.packet y).label k) ((B.packet x).label j) ≠ 0 → SamePairing B x y j k) →
      ∀ (j : N.Occ) (k : (B.packet q.residual).Occ) (T : (B.group p.residual).Irr.{g,r} →₀ ℂ),
      T ((B.packet p.residual).label j.1) ≠ 0 →
      InductionSquare T H (M.label ((B.packet q.residual).label k)) I →
      ∃ s : M.Summand ((B.packet q.residual).label k),
        I (M.label _ s) (N.label _ j.2) ≠ 0 ∧
        SamePairing B x y (N.matchOcc j) (M.matchOcc ⟨k,s⟩) ∧
        SamePairing B p.residual q.residual j.1 k ∧
        ∃ f : ((B.group y).model (M.label _ s)).representation.IntertwiningMap
            (R.ind q ((B.packet q.residual).toSupport k)), Function.Injective f

end Langlands.Endoscopy.CoTempered
