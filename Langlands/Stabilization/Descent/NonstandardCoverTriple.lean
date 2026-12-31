import Langlands.Stabilization.Descent.NonstandardCoverIsogeny

/-! # The nonstandard triple on the simply connected derived covers -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted

namespace CoverIsogeny

/-- The cocharacter square and the signed matching induced on the covers. -/
def Induced {F : Type} [Field F] {A B M N : Pinned F} (L : LeviTriple M N)
    (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N) (T : Triple A B) : Prop :=
  Commutes L X Y T.j ∧
    ∀ i, X.index (T.τ i) = L.τ (Y.index i) ∧ T.b i = L.b (Y.index i)

end CoverIsogeny

open CoverIsogeny

/-- The triple of VII.9.3 and VII.9.5, with the original factors.
Both distinguished chambers upstairs are derived from the data below. -/
def NonstandardCoverTripleStatement : Prop :=
  ∀ (F : Type) [Field F] (A B M N : Pinned F) (L : LeviTriple M N)
    (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N),
    Based X → Based Y →
    ∃ T : Triple A B, Induced L X Y T ∧ ∀ T' : Triple A B, Induced L X Y T' → T' = T

end Langlands.Stabilization.Descent.Nonstandard
