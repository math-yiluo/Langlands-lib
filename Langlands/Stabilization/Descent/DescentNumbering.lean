import Langlands.Stabilization.Descent.NonstandardBound
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Numbering a nonconstant component of a nonstandard triple -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound

namespace DescentGeometry

variable {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B)

/-- Number both simple systems in the same order, using the root-to-coroot
pairing of the first group for the rows and columns of `M`. -/
def HasNumbering {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℚ) : Prop :=
  ∃ e : Fin n ≃ ↥(component i),
    (∀ x y, G.datum.datum.pairing (T.τ (e x).val.val) (T.τ (e y).val.val) = M x y) ∧
    (∀ x y, B.datum.datum.pairing (e x).val.val (e y).val.val = M y x) ∧
    ∀ x, scales T i (e x) = b x

/-- The larger scale occurs on the short first roots. The last vertex
is short for type B and long for type C. -/
def Numbered (a : ℚ) : Kind → Prop
  | .identity => False
  | .BC n => 2 ≤ n ∧ HasNumbering T i (CartanMatrix.B n)
      (fun x => if x.val + 1 = n then 2 * a else a)
  | .CB n => 2 ≤ n ∧ HasNumbering T i (CartanMatrix.C n)
      (fun x => if x.val + 1 = n then a else 2 * a)
  | .F4 => HasNumbering T i CartanMatrix.F₄ (fun x => if x.val < 2 then a else 2 * a)
  | .G2 => HasNumbering T i CartanMatrix.G₂ (fun x => if x.val = 0 then a else 3 * a)

end DescentGeometry

/-- Recover the ordered Cartan matrices for the given positive-cost profile,
including either name of the double edge in rank two. -/
def DescentNumberingStatement : Prop :=
  ∀ {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B)
    (k : Kind), Profile (scales T i) k → 0 < k.cost →
      ∃ a : ℚ, 0 < a ∧ DescentGeometry.Numbered T i a k

end Langlands.Stabilization.Descent
