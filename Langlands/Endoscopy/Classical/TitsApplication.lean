import Langlands.Endoscopy.Classical.TitsCompatibility
import Langlands.Endoscopy.Classical.TitsUnitaryBased

/-! # Pinned representatives and products on standard p-adic Levis -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits

open GenericIntertwining
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w

namespace Frame

variable {k : Kind} {n : ℕ} {K : Type v} [Field K] {G : Type w} [Group G]
  (A : Frame k n K G) [TopologicalSpace G] (L M N : Levi k n) (D E H : Parabolic G)

/-- A based rational representative given by every reduced expression of
the connected part, with the indicated right component factor. -/
def Pinned (a : Signed n) (g : G) : Prop :=
  A.read g = matrix k K a ∧ A.Based D E g ∧
  (g ∈ A.connected ↔ ¬ outside k a) ∧ (Carries D E g ↔ L.FullRelative M a) ∧
  (∃ W : List (Simple k n), Reduced (connectedPart k a) W) ∧
  (∀ W : List (Simple k n), Reduced (connectedPart k a) W →
    A.read g = (W.map (Simple.pinned K)).prod * componentMatrix K k a) ∧
  ∀ (y : Lattice n) (t : Kˣ), A.read g * torus k K y t = torus k K (a.act y) t * A.read g

/-- The discrepancy in the source Levi and the product of the corresponding
intertwining lifts whenever both maps transport the full Levis. -/
def Path (F : Type u) [Field F] [Algebra F K] : Prop :=
  ∀ a b : Signed n, A.Allows a → A.Allows b → L.Relative M a → M.Relative N b →
    ∃ (g f j : G) (x : L.splitCenter) (c : Fˣ →* D.M),
      A.Pinned L M D E a g ∧ A.Pinned M N E H b f ∧ A.Pinned L N D H (b.comp a) j ∧
      x.val = defect k a b ∧ x.val = ∑ r ∈ returning k.dual a b, counterpart r ∧
      A.Represents D F x c ∧ c (-1) ∈ Subgroup.center D.M ∧ c (-1) ^ 2 = 1 ∧
      f * g = j * (c (-1) : G) ∧
      (L.FullRelative M a → M.FullRelative N b →
        ∃ (s : Lift D E) (t : Lift E H) (q : Lift D H) (p : LiftProduct s t q),
          s.rep = g ∧ t.rep = f ∧ q.rep = j ∧ p.z⁻¹ = c (-1) ∧ p.z ^ 2 = 1)

end Frame

/-- The pinned product law for standard Levis in split types B and C
and in both parities of the quasi-split unitary groups. -/
def ApplicationStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    (c d e : Cuts n),
    (BC.frame F b n).Path (BC.level b c) (BC.level b d) (BC.level b e)
      (SplitBC.standardParabolic F c) (SplitBC.standardParabolic F d)
      (SplitBC.standardParabolic F e) F.Carrier) ∧
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : SplitBC.Family) (n : ℕ) (c d e : Cuts n),
    (Unitary.frame F E b n).Path (Unitary.level b c) (Unitary.level b d) (Unitary.level b e)
      (QuasiSplitUnitary.standardParabolic F E b c) (QuasiSplitUnitary.standardParabolic F E b d)
      (QuasiSplitUnitary.standardParabolic F E b e) F.Carrier


end Langlands.Endoscopy.ClassicalTits
