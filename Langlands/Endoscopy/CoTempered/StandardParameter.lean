import Langlands.Endoscopy.Parameter.ConjugateTensorOrder
import Langlands.Endoscopy.Parameter.LClassOperations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # The parameter calculation for classical standard data in AGIKMS, Lemma 7.1.1 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure

universe u
namespace StandardParameter

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A summand with its degree, in a chosen basis. -/
abbrev Piece := Σ n, LRep nonarchimedean (weilSubgroup F E) n

variable {F E} {n : ℕ}

/-- Simultaneous conjugacy to the direct sum, with arbitrary ordering of the multiset. -/
def Realizes (φ : LRep nonarchimedean (weilSubgroup F E) n) (m : Multiset (Piece F E)) : Prop :=
  ∃ (r : ℕ) (v : Fin r → Piece F E), Finset.univ.val.map v = m ∧
    ∃ (e : (Σ i, Fin (v i).1) ≃ Fin n) (g : ComplexGL n),
      ∀ t : weilSubgroup F E × SL₂, g.val * (φ.val t).val =
        Matrix.reindex e e (Matrix.blockDiagonal' fun i => ((v i).2.val t).val) * g.val

/-- Character on the entire Langlands group, including the Deligne variable. -/
def character (φ : LRep nonarchimedean (weilSubgroup F E) n) (t : weilSubgroup F E × SL₂) : ℂ :=
  Matrix.trace (φ.val t).val

variable (c : Option (QuadraticWeilLift F E))

/-- Ordinary dual for the split case and conjugate dual for a quadratic lift. -/
def reflect (φ : LRep nonarchimedean (weilSubgroup F E) n) :
    LRep nonarchimedean (weilSubgroup F E) n :=
  match c with
  | none => dualL φ
  | some s => dualL (s.conjugateL φ)

/-- GL data and the opposite blocks in the standard representation of a classical dual group. -/
def paired (m : Multiset (Piece F E)) : Multiset (Piece F E) :=
  m + m.map (fun x => ⟨x.1, reflect c x.2⟩)

/-- The zero-exponent pieces absorbed into the tempered parameter. -/
def zeroPart (d : Multiset (ℝ × Piece F E)) : Multiset (Piece F E) :=
  (d.filter fun x => x.1 = 0).map Prod.snd

/-- Discard the zero exponents and reflect just the negative ones. -/
def positivePart (d : Multiset (ℝ × Piece F E)) : Multiset (Piece F E) :=
  (d.filter fun x => x.1 ≠ 0).map fun x =>
    if x.1 < 0 then ⟨x.2.1, reflect c x.2.2⟩ else x.2

end StandardParameter
open StandardParameter

/-- Virtual character increment for Tadić's rearrangement of classical Langlands data.
`β` is the GL parameter, `τ` and `τ'` are the old and new tempered parameters, and
`φ` and `φ'` are the old and new full parameters. -/
def StandardParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (c : Option (QuadraticWeilLift F E)) (d : Multiset (ℝ × Piece F E))
    (m : Multiset (Piece F E)) {b a a' n n' : ℕ}
    (β : LRep nonarchimedean (weilSubgroup F E) b)
    (τ : LRep nonarchimedean (weilSubgroup F E) a)
    (τ' : LRep nonarchimedean (weilSubgroup F E) a')
    (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (φ' : LRep nonarchimedean (weilSubgroup F E) n'),
    Realizes β (d.map Prod.snd) →
    Realizes τ' (⟨a, τ⟩ ::ₘ paired c (zeroPart d)) →
    Realizes φ (⟨a, τ⟩ ::ₘ paired c m) →
    Realizes φ' (⟨a', τ'⟩ ::ₘ paired c (positivePart c d + m)) →
    ∀ t, character φ' t - character φ t = character β t + character (reflect c β) t

end Langlands.Endoscopy.CoTempered
