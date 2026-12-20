import Langlands.Endoscopy.Classical.TitsProduct
import Langlands.Endoscopy.Classical.SplitBCJacquetCell

/-! # Split symplectic and odd orthogonal coordinates for Tits lifts -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u v w

namespace Frame

variable {k : Kind} {n : ℕ} {K : Type v} [Field K] {G : Type w} [Group G]
  (A : Frame k n K G) (L M : Levi k n) [TopologicalSpace G] (D E : Parabolic G)

/-- Exact range of the cocharacter lattice in split coordinates. -/
def Exhausts (F : Type u) [Field F] [Algebra F K] : Prop :=
  ∀ x : Lattice n, (∃ c : Fˣ →* D.M, A.Represents D F x c) → x ∈ L.splitCenter

/-- The rational connected Levi transporter modulo right multiplication by
the connected source Levi. The ambient group may be disconnected. -/
def Classifies : Prop :=
  ∀ g : G, A.CarriesConnected D E g ↔
    ∃! a : Signed n, A.Allows a ∧ L.Relative M a ∧
      ∃ m ∈ D.M ⊓ A.connected, A.read g = matrix k K a * A.read m

end Frame

namespace BC

open SplitBC (Family points standardParabolic)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) {n : ℕ}

def kind : Kind := match b with
  | .sp => .symplectic
  | .oddSO => .odd

def frame (n : ℕ) : Frame (kind b) n F.Carrier (points b n F.Carrier) where
  read := by cases b <;> exact fun g => g.val.val
  connected := ⊤
  both := false

def level (c : Cuts n) : Levi (kind b) n where
  level i := -SplitBC.cutLabel b c (SplitBC.row b i)
  galois := Signed.identity n
  extended := false

/-- Actual split central cocharacters and transport of the standard block Levis. -/
def GeometryStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ) (c : Cuts n),
    let A := frame F b n
    let D := standardParabolic (b := b) F c
    A.Realizes (level b c) D F.Carrier ∧ A.Exhausts (level b c) D F.Carrier ∧
    ∀ d : Cuts n, A.Transport (level b c) (level b d) D (standardParabolic F d)

attribute [local instance] SplitBC.padic_charZero

/-- Specialize the product constructor to the standard parabolics. -/
def correction (hp : ProductStatement.{u,u,u}) (hg : GeometryStatement.{u})
    (c d e : Cuts n) (a z : Signed n)
    (ha : (level b c).Relative (level b d) a) (hz : (level b d).Relative (level b e) z) :=
  product hp (hg F b n c).1 (hg F b n d).1.2.1 (hg F b n e).1.2.1
    ((hg F b n c).2.2 d) ((hg F b n d).2.2 e) ((hg F b n c).2.2 e) a z
    (by intro h; cases b <;> cases h) (by intro h; cases b <;> cases h)
    ⟨ha, rfl, by simp [level]⟩ ⟨hz, rfl, by simp [level]⟩

end BC
end Langlands.Endoscopy.ClassicalTits
