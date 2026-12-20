import Langlands.Endoscopy.Classical.TitsUnitaryRange

/-! # The unitary Tits action on matrix Levi blocks -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open GenericIntertwining
open EvenOrthogonal (Cuts)
open SplitBC (Family size)
open SplitBC.LeviBlocks (blockMat midMat)
open QuasiSplitUnitary (points standardParabolic conjugation conjugation_sq)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : Family) {n : ℕ}

abbrev Chart (c : Cuts n) :=
  (c.Blocks E.Carrier × points F E b (n - c.last)) ≃* (standardParabolic F E b c).M

/-- Use the initial and middle diagonal submatrices as the independent coordinates. -/
def Reads {c : Cuts n} (φ : Chart F E b c) : Prop :=
  ∀ x y, (∀ j, blockMat b c (φ (x, y)).val.val.val j = (x j).val) ∧
    midMat b c (φ (x, y)).val.val.val = y.val.val

/-- The pinned conjugate inverse transpose on the exchanged blocks and
identity on the smaller unitary group. -/
def Acts {c d : Cuts n} (B : BlockMap c d) (e : c.last = d.last)
    (φ : Chart F E b c) (ψ : Chart F E b d)
    (w : Lift (standardParabolic F E b c) (standardParabolic F E b d)) : Prop :=
  ∀ x y, w.rep * (φ (x, y)).val * w.rep⁻¹ =
    (ψ (B.act (conjugation F E) (conjugation_sq F E) x,
      cast (congrArg (fun j => ↥(points F E b (n - j))) e) y)).val

/-- Simultaneous unitary Levi coordinates and actual lifts for every block map. -/
def ActionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : Family) (n : ℕ),
    ∃ φ : ∀ c : Cuts n, Chart F E b c, (∀ c, Reads F E b (φ c)) ∧
      ∀ (c d : Cuts n) (B : BlockMap c d) (a : Signed (size b n)), Corresponds b B a →
        ∃ (e : c.last = d.last) (w : Lift (standardParabolic F E b c) (standardParabolic F E b d)),
          (frame F E b n).read w.rep = matrix .linear E.Carrier a ∧ Acts F E b B e (φ c) (φ d) w

end Langlands.Endoscopy.ClassicalTits.Unitary
