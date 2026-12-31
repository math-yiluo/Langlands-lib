import Langlands.Stabilization.Descent.NonstandardBound
import Langlands.Endoscopy.Weighted.DiagramDerivedCover

/-! # The nonstandard induction bound on the derived cover of a standard Levi -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted

namespace Bound

variable {F : Type} [Field F] {A B C D : Pinned F}

/-- A rational standard Levi in the ambient group and the simply
connected cover of its derived group with the compatible base. -/
structure LeviFace (B D : Pinned F) where
  levi : Pinned F
  cut : D.datum.Y
  face : DiagramStandardFace D levi cut
  cover : DiagramDerivedCover B levi
  based : ∀ i, i ∈ B.datum.simple ↔ cover.index i ∈ levi.datum.simple

/-- The absolute simple components form one Galois orbit. -/
def OneOrbit (D : Pinned F) : Prop :=
  ∀ i j : Vertex D, ∃ x ∈ component i, ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
    (D.pin.galoisAction σ).indexEquiv x.val = j.val

namespace LeviFace

variable (E : LeviFace B D)

def index : B.datum.I ↪ D.datum.I := E.cover.index.toEmbedding.trans E.face.index

def vertex : Vertex B ↪ Vertex D :=
  E.index.subtypeMap fun {i} hi => (E.face.simple _).mp ((E.based i).mp hi)

def Proper : Prop := ∃ i : Vertex D, D.datum.datum.root' i.val E.cut ≠ 0

def Compatible (T : Triple A B) (U : Triple C D) : Prop :=
  ∀ i : Vertex B, ∃ q : ℚ, 0 < q ∧
    ∀ j ∈ component i, U.b (E.index j.val) = q * T.b j.val

end LeviFace
end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Comparison for the covers in VII.9.5 after reduction to one
Galois orbit of components for the strict inequality. -/
def NonstandardLeviBoundStatement : Prop :=
  ∀ (F : Type) [Field F] (A B C D : Pinned F) (T : Triple A B) (U : Triple C D)
    (E : LeviFace B D),
    (∀ i j, D.datum.datum.pairing (E.index i) (E.index j) = B.datum.datum.pairing i j) ∧
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i,
      E.index ((B.pin.galoisAction σ).indexEquiv i) =
        (D.pin.galoisAction σ).indexEquiv (E.index i)) ∧
    (∀ i : Vertex B, degree (E.vertex i) ≤ degree i ∧
      (¬Profile (scales U (E.vertex i)) .identity → degree i = degree (E.vertex i))) ∧
    (E.Compatible T U → inductionBound T ≤ inductionBound U ∧
      (E.Proper → OneOrbit D → 0 < inductionBound U → inductionBound T < inductionBound U))

end Langlands.Stabilization.Descent.Nonstandard
