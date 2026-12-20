import Langlands.Endoscopy.Classical.TitsBlocks

/-! # The pinned Levi action in types B and C -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.BC

open GenericIntertwining SplitBC Tempered
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) {n : ℕ}

/-- Compare standard Levi coordinates for two different flags. -/
def Acts {c d : Cuts n} (B : BlockMap c d) (e : c.last = d.last)
    (w : Lift (standardParabolic (b := b) F c) (standardParabolic F d)) : Prop :=
  ∀ (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier),
    w.levi (LeviBlocks.leviEquiv c (x, y)) = LeviBlocks.leviEquiv d
      (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
        cast (congrArg (fun j => ↥(points b (n - j) F.Carrier)) e) y)

/-- Every signed block map has the prescribed matrix lift. Its conjugation
is the pinned block action, specializing to `IsSplitBCLift` on a single flag. -/
def ActionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ) (c : Cuts n),
    (∀ (d : Cuts n) (B : BlockMap c d) (a : Signed n) (ha : Corresponds B a),
      ∃ w : Lift (standardParabolic (b := b) F c) (standardParabolic F d),
        (frame F b n).read w.rep = matrix (kind b) F.Carrier a ∧ Acts F b B ha.1 w) ∧
    ∀ D : SignedBlocks c.width, ∃ (a : Signed n)
        (w : Lift (standardParabolic (b := b) F c) (standardParabolic F c)),
      Corresponds (BlockMap.ofSelf D) a ∧ (level b c).Relative (level b c) a ∧
      (frame F b n).read w.rep = matrix (kind b) F.Carrier a ∧ IsSplitBCLift F b c D w

end Langlands.Endoscopy.ClassicalTits.BC
