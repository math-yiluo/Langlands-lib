import Langlands.Endoscopy.Classical.TitsSplitBC

/-! # Rational Weyl classes and the Borel-preserving representative -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u v w

namespace Frame

variable {k : Kind} {n : ℕ} {K : Type v} [Field K] {G : Type w} [Group G]
  (A : Frame k n K G) (L M : Levi k n) [TopologicalSpace G] (D E : Parabolic G)

def Upper (g : G) : Prop := ∀ i j, j < i → A.read g i j = 0

def Diagonal (g : G) : Prop := ∀ i j, i ≠ j → A.read g i j = 0

/-- Carry both the connected Levi and its upper triangular and diagonal pair. -/
def Based (g : G) : Prop :=
  A.CarriesConnected D E g ∧ ∀ m ∈ D.M ⊓ A.connected,
    (A.Upper m ↔ A.Upper (g * m * g⁻¹)) ∧ (A.Diagonal m ↔ A.Diagonal (g * m * g⁻¹))

/-- The same signed action indexes the transporter modulo the connected Levi
and the transporter of Borel pairs modulo the torus. -/
def WeylRange : Prop :=
  A.Classifies L M D E ∧
  (∀ (a : Signed n), A.Allows a → L.Relative M a →
    ∃ j : G, A.read j = matrix k K a ∧ A.Based D E j) ∧
  ∀ g : G, A.Based D E g ↔
    ∃! a : Signed n, A.Allows a ∧ L.Relative M a ∧
      ∃ m ∈ D.M ⊓ A.connected, A.Diagonal m ∧ A.read g = matrix k K a * A.read m

end Frame

/-- Both rational transporter descriptions for the split B and C groups. -/
def BC.ClassificationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ) (c d : Cuts n),
    (BC.frame F b n).WeylRange (BC.level b c) (BC.level b d)
      (SplitBC.standardParabolic F c) (SplitBC.standardParabolic F d)

end Langlands.Endoscopy.ClassicalTits
