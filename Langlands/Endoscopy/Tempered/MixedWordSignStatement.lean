import Langlands.Endoscopy.Tempered.MixedPinnedShiftStatement
import Langlands.Endoscopy.Tempered.MixedLeviActionStatement
import Langlands.Endoscopy.CoTempered.OrderedSwap
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Determinant of a fixed mixed word -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits MixedPinned CoTempered
open EvenOrthogonal (StandardFlag)
open Parameter Parameter.LocalKind
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u v w i g r o h z l
attribute [local instance] SplitBC.padic_charZero

/-- Extend the representative of `PacketTable.Presentation.component` to
arbitrary proper slots, using one of the two places of each good slot. -/
def MixedLevi.wordComponent {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (p : B.ProperInduction x) (flip : Fin p.t → ZMod 2) (s : A (B.P p.residual).I) :
    A (B.P x).I :=
  BlockProjection.pad p.keep s +
    ∑ j : {j // B.C.goodType (B.P x).group (p.gl j)},
      flip j.val • e (p.places (.inr (j,false)))

set_option maxHeartbeats 1600000 in
/-- For a fixed tuple the omitted GL slots have even total flipped width.
The same pure lift realizes every residual correction, and the corrected
representative belongs to the connected group exactly on plus components. -/
def MixedWordSignStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    {V : Type h} [Group V] [TopologicalSpace V]
    {τ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.TensorCatalog τ)
    (_A : PacketCoordinates B),
    B.C.kind (B.P p.residual).group = .evenO →
    let n := fun j => B.C.dim (p.gl j)
    ∀ D : SignedBlocks n, signedAction B.C.dualConj D.perm D.sign p.gl = p.gl →
      (∑ j : {j // ¬ B.C.goodType (B.P x).group (p.gl j)},
        D.sign j.val * (n j.val : ZMod 2)) = 0 ∧
      (∀ s, (B.P x).family.det (MixedLevi.wordComponent p D.sign s) =
        (B.P p.residual).family.det s + D.parity) ∧
      ∀ (ho : OrderedSwap.Outer B p.residual) (L : B.GeneralLinear)
        (P : ParabolicModel (B.group x).X (p.Levi L))
        {q : ℕ} [Fact q.Prime] (F : PadicField.{z} q) (m : ℕ) (d : F.Carrierˣ)
        (E : Type l) [Field E] [CharZero E] [Algebra F.Carrier E] (b : E)
        (hb : b ^ 2 = algebraMap F.Carrier E d) (f : StandardFlag m d)
        (hf : f.wing = none ∨ f.cuts.last = m)
        (γ : (B.group x).X ≃* Even.fullPoints m d)
        (i : (B.group p.residual).X ≃* Even.fullPoints (m - f.cuts.last) d)
        (ρ : ↥f.cuts.ends ≃ Fin p.t) (h : ∀ j, n (ρ j) = f.cuts.width j)
        (α : p.GLProduct L ≃ₜ* (∀ j, GeneralLinear (n j) F.Carrier)),
        (∀ t, t ∈ (B.group x).identity ↔ γ t ∈ Even.special m d) →
        (∀ a c, γ (P.lift (a, c)) =
          ((Even.FullLevi.stableProduct f hf).equiv (reorder ρ h (α a), i c)).val) →
        ∃ (w : P.Lift) (θ : p.GLProduct L ≃ₜ* p.GLProduct L),
          (∀ t, w.act t = (θ t.1, t.2)) ∧
          (∀ a, α (θ a) = permuteBlocks n D.perm D.size D.sign
            (H := fun k => GeneralLinear k F.Carrier)
            (fun k => glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) k (one_mul 1)) (α a)) ∧
          (w.rep ∈ (B.group x).identity ↔ D.parity = 0) ∧
          ∀ J : OrderedSwap.Reflections B,
            i (J p.residual ho).ε = Even.FullLevi.chart F _ d (EvenOrthogonal.epsilon _ d) →
            ∀ s : A (B.P p.residual).I,
              let δ := OrderedSwap.shift J p.residual s
              let a : (B.group x).X := P.lift (1, δ)
              let t := a * w.rep
              t = w.rep * a ∧
              (t ∈ (B.group x).identity ↔ MixedLevi.wordComponent p D.sign s ∈ (B.P x).family.plus) ∧
              ∀ y, y = t ↔ ∃ v : Signed (m + 1),
                Even.Corresponds (relabel ρ h D) ((B.P p.residual).family.det s) v ∧
                (Even.fullFrame m d b hb).read (γ y) = matrix .even E v

end Langlands.Endoscopy.Tempered
