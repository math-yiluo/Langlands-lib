import Langlands.Endoscopy.Tempered.MixedPinnedLiftStatement
import Langlands.Endoscopy.Classical.EvenFullLevi

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification ClassicalTits MixedPinned
open EvenOrthogonal (StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u v g
attribute [local instance] SplitBC.padic_charZero

/-- In the full block product the pure lift works for both residual components.
Its correction by the residual reflection is the unique representative with
the indicated pinned matrix in split coordinates. -/
def MixedPinnedShiftStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (b : K)
    (hb : b ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d)
    (hs : s.wing = none ∨ s.cuts.last = m)
    {G X R : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group X] [TopologicalSpace X] [Group R] [TopologicalSpace R]
    (P : ParabolicModel G (X × R)) (γ : G ≃* Even.fullPoints m d)
    (i : R ≃* Even.fullPoints (m - s.cuts.last) d)
    {I : Type} [Fintype I] (n : I → ℕ) (ρ : ↥s.cuts.ends ≃ I)
    (h : ∀ j, n (ρ j) = s.cuts.width j) (α : X ≃ₜ* (∀ j, GeneralLinear (n j) F.Carrier)),
    (∀ x y, γ (P.lift (x, y)) =
      ((Even.FullLevi.stableProduct s hs).equiv (reorder ρ h (α x), i y)).val) →
    ∀ D : SignedBlocks n, ∃ (w : P.Lift) (θ : X ≃ₜ* X),
      (∀ t, w.act t = (θ t.1, t.2)) ∧
      (∀ x, α (θ x) = permuteBlocks n D.perm D.size D.sign
        (H := fun k => GeneralLinear k F.Carrier)
        (fun k => glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) k (one_mul 1)) (α x)) ∧
      ∀ z : ZMod 2,
        let δ := if z = 0 then (1 : R) else
          i.symm (Even.FullLevi.chart F _ d (EvenOrthogonal.epsilon _ d))
        let l : G := P.lift (1, δ)
        let t := l * w.rep
        δ ^ 2 = 1 ∧ t = w.rep * l ∧ (γ t ∈ Even.special m d ↔ D.parity + z = 0) ∧
          ∀ y : G, y = t ↔ ∃ a : Signed (m + 1), Even.Corresponds (relabel ρ h D) z a ∧
            (Even.fullFrame m d b hb).read (γ y) = matrix .even K a

end Langlands.Endoscopy.Tempered
