import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Endoscopy.Weighted.DiagramDerivedCover

/-! # Inducing a nonstandard isogeny on simply connected derived covers -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted

namespace CoverIsogeny

variable {F : Type} [Field F] {A B M N : Pinned F}

/-- Simple roots of the cover correspond to the prescribed simple roots downstairs. -/
def Based (X : DiagramDerivedCover A M) : Prop :=
  ∀ i, i ∈ A.datum.simple ↔ X.index i ∈ M.datum.simple

def index (L : LeviTriple M N) (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N) :
    B.datum.I ≃ A.datum.I :=
  (Y.index.trans L.τ).trans X.index.symm

def Commutes (L : LeviTriple M N) (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N)
    (j : Isogeny A.datum B.datum) : Prop :=
  ∀ y, Y.e.baseChange ℚ (j.push y) = L.j.push (X.e.baseChange ℚ y)

end CoverIsogeny

open CoverIsogeny

/-- The cocharacter square determines both rational maps and the
inherited signed root and coroot factors. -/
def NonstandardCoverIsogenyStatement : Prop :=
  ∀ (F : Type) [Field F] (A B M N : Pinned F) (L : LeviTriple M N)
    (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N),
    Based X → Based Y →
    ∃ j : Isogeny A.datum B.datum, Commutes L X Y j ∧
      (∀ i, j.push (ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i))) =
        L.b (Y.index i) • ratMap B.datum.Y (B.datum.datum.coroot i)) ∧
      (∀ i, j.pull (ratMap B.datum.X (B.datum.datum.root i)) =
        L.b (Y.index i) • ratMap A.datum.X (A.datum.datum.root (index L X Y i))) ∧
      ∀ j' : Isogeny A.datum B.datum, Commutes L X Y j' → j' = j

end Langlands.Stabilization.Descent.Nonstandard
