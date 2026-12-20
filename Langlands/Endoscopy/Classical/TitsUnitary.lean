import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.UnitaryJacquetCell

/-! # Quasi-split unitary groups in absolute type A coordinates -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open SplitBC (Family size cutLabel)
open QuasiSplitUnitary (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) {n : ℕ}

def frame (n : ℕ) : Frame .linear (size b n) E.Carrier (points F E b n) where
  read g := g.val.val
  connected := ⊤
  both := false

/-- Negative reversal on cocharacters, in the entire absolute diagonal torus. -/
def descent (r : ℕ) : Signed r := ⟨Fin.revPerm, fun _ => true⟩

def level (c : Cuts n) : Levi .linear (size b n) where
  level i := -cutLabel b c i
  galois := descent _
  extended := false

/-- Rational realization of the central lattice and the prescribed type A
matrices in the unitary groups of both parities. -/
def GeometryStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : Family) (n : ℕ) (c : Cuts n),
    let A := frame F E b n
    let D := standardParabolic F E b c
    A.Realizes (level b c) D F.Carrier ∧ A.Exhausts (level b c) D F.Carrier ∧
    ∀ d : Cuts n, A.Transport (level b c) (level b d) D (standardParabolic F E b d)

attribute [local instance] SplitBC.padic_charZero

def correction (hp : ProductStatement.{u,v,v}) (hg : GeometryStatement.{u,v})
    (c d e : Cuts n) (a z : Signed (size b n))
    (ha : (level b c).Relative (level b d) a) (hz : (level b d).Relative (level b e) z) :=
  product hp (hg F E b n c).1 (hg F E b n d).1.2.1 (hg F E b n e).1.2.1
    ((hg F E b n c).2.2 d) ((hg F E b n d).2.2 e) ((hg F E b n c).2.2 e) a z
    (by intro h; cases h) (by intro h; cases h)
    ⟨ha, rfl, by simp [level]⟩ ⟨hz, rfl, by simp [level]⟩

end Langlands.Endoscopy.ClassicalTits.Unitary
