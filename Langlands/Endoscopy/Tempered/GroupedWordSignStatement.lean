import Langlands.Endoscopy.Tempered.GroupedComponentStatement
import Langlands.Endoscopy.Tempered.MixedPinnedShiftStatement
import Langlands.Endoscopy.CoTempered.OrderedSwap

/-! # The even orthogonal sign for grouped tempered factors -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits MixedPinned CoTempered GroupedLevi
open EvenOrthogonal (StandardFlag)
open Parameter Parameter.LocalKind
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u v w i g r o h z l
attribute [local instance] SplitBC.padic_charZero

set_option maxHeartbeats 1600000 in
/-- The determinant sees the full flipped width for a fixed tuple of multisets.
The same pure lift works for all residual corrections in the full block chart. -/
def GroupedWordSignStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : GroupedLevi B x)
    {V : Type h} [Group V] [TopologicalSpace V]
    {τ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.TensorCatalog τ)
    (_A : PacketCoordinates B), B.Presents x → B.Presents p.residual → x.G.Tempered x.ψ →
    B.C.kind (B.P p.residual).group = .evenO →
    ∀ D : SignedBlocks p.width,
      signedAction (Multiset.map B.C.dualConj) D.perm D.sign p.gl = p.gl →
      (∑ j, D.sign j * (B.P x).family.det (slot (B.P x) (p.gl j))) = D.parity ∧
      (∀ s, (B.P x).family.det (p.vector D.sign s) = (B.P p.residual).family.det s + D.parity) ∧
      ∀ {X : Type g} [Group X] [TopologicalSpace X]
        (P : ParabolicModel (B.group x).X (X × (B.group p.residual).X))
        {q : ℕ} [Fact q.Prime] (F : PadicField.{z} q) (m : ℕ) (d : F.Carrierˣ)
        (E : Type l) [Field E] [CharZero E] [Algebra F.Carrier E] (b : E)
        (hb : b ^ 2 = algebraMap F.Carrier E d) (f : StandardFlag m d)
        (hf : f.wing = none ∨ f.cuts.last = m)
        (γ : (B.group x).X ≃* Even.fullPoints m d)
        (i : (B.group p.residual).X ≃* Even.fullPoints (m - f.cuts.last) d)
        (ρ : ↥f.cuts.ends ≃ Fin p.t) (h : ∀ j, p.width (ρ j) = f.cuts.width j)
        (α : X ≃ₜ* (∀ j, GeneralLinear (p.width j) F.Carrier)),
        (∀ t, t ∈ (B.group x).identity ↔ γ t ∈ Even.special m d) →
        (∀ a c, γ (P.lift (a, c)) =
          ((Even.FullLevi.stableProduct f hf).equiv (reorder ρ h (α a), i c)).val) →
        ∃ (w : P.Lift) (θ : X ≃ₜ* X),
          (∀ t, w.act t = (θ t.1, t.2)) ∧
          (∀ a, α (θ a) = permuteBlocks p.width D.perm D.size D.sign
            (H := fun k => GeneralLinear k F.Carrier)
            (fun k => glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) k (one_mul 1)) (α a)) ∧
          (w.rep ∈ (B.group x).identity ↔ D.parity = 0) ∧
          ∀ s : A (B.P p.residual).I,
            let z := (B.P p.residual).family.det s
            let δ := if z = 0 then 1 else
              i.symm (Even.FullLevi.chart F _ d (EvenOrthogonal.epsilon _ d))
            let a : (B.group x).X := P.lift (1, δ)
            let t := a * w.rep
            δ ^ 2 = 1 ∧ t = w.rep * a ∧
            (t ∈ (B.group x).identity ↔ p.vector D.sign s ∈ (B.P x).family.plus) ∧
            (∀ J : OrderedSwap.Reflections B, ∀ ho : OrderedSwap.Outer B p.residual,
              i (J p.residual ho).ε = Even.FullLevi.chart F _ d (EvenOrthogonal.epsilon _ d) →
              δ = OrderedSwap.shift J p.residual s) ∧
            ∀ y, y = t ↔ ∃ v : Signed (m + 1), Even.Corresponds (relabel ρ h D) z v ∧
              (Even.fullFrame m d b hb).read (γ y) = matrix .even E v

end Langlands.Endoscopy.Tempered

