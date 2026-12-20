import Langlands.Endoscopy.CoTempered.BadInduction
import Langlands.Endoscopy.CoTempered.StandardParameter

/-! # L-parameters of the multisegments in a classical standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter StandardModules
open Langlands.LocalFactor CommonClosure

universe u g r l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {c : Option (QuadraticWeilLift F E)}

/-- Parameters of the GL segments. The opposite segment at a negative midpoint
has the character of the conjugate dual. -/
structure SegmentParameters (S : StandardModules.{g,r,l} Λ)
    (c : Option (QuadraticWeilLift F E)) where
  rep : ∀ s : HalfSegment Λ, LRep nonarchimedean (weilSubgroup F E) (S.size s)
  dual : ∀ s : HalfSegment Λ, s.mid < 0 → ∀ z,
    character (rep ⟨S.dual s.ρ, -s.mid, s.len⟩) z = character (reflect c (rep s)) z

namespace SegmentParameters
variable (A : SegmentParameters S c)

def piece (s : HalfSegment Λ) : Piece F E := ⟨S.size s, A.rep s⟩

/-- The standard representation of a classical parameter with tempered
parameter `τ` and GL multisegment `m`. -/
def Standard {n a : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (m : HalfMultisegment Λ) (τ : LRep nonarchimedean (weilSubgroup F E) a) : Prop :=
  Realizes φ (⟨a, τ⟩ ::ₘ paired c (m.map A.piece))

end SegmentParameters

/-- The change in character from adding the noncentral segments to the
standard multisegment and inducing the tempered part by the central ones. -/
def SegmentParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {c : Option (QuadraticWeilLift F E)} (A : SegmentParameters S c)
    (d m : HalfMultisegment Λ) {b a a' n n' : ℕ}
    (β : LRep nonarchimedean (weilSubgroup F E) b)
    (τ : LRep nonarchimedean (weilSubgroup F E) a)
    (τ' : LRep nonarchimedean (weilSubgroup F E) a')
    (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (φ' : LRep nonarchimedean (weilSubgroup F E) n'),
    Realizes β (d.map A.piece) → A.Standard τ' (centralPart d) τ →
    A.Standard φ m τ → A.Standard φ' (m + S.positive d) τ' →
    ∀ z, character φ' z - character φ z = character β z + character (reflect c β) z

end Langlands.Endoscopy.CoTempered
