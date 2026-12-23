import Langlands.Endoscopy.LieKernel.Comparison

/-! # Invariant pairings with prescribed correspondence on toral directions -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

/-- Match both variables on geometric Cartans using the same conjugator for
the two variables on each side. The vectors evaluated by the forms are rational. -/
def NonstandardPairingsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K} (T : LeviTriple A B),
    ∃ (P : Pairing A.group) (Q : Pairing B.group),
      ∀ (g : Lie.AffinePoints A.group K) (h : Lie.AffinePoints B.group K)
        (v w : A.lie) (v' w' : B.lie) (U V : ToralPoint A.datum K),
        AtTorus A g v U → AtTorus A g w V →
        AtTorus B h v' (T.lieMap U) → AtTorus B h w' (T.lieMap V) →
        Q.form v' w' = P.form v w

end Langlands.Endoscopy.LieKernel
