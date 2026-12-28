import Langlands.Endoscopy.Rigid.Global.TorusDualityStatement
import Langlands.Endoscopy.Rigid.Global.ReductiveObstruction

/-! # Kaletha's global duality for connected reductive groups

*Global rigid inner forms and multiplicities of discrete automorphic
representations*, Theorem 3.8.1.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois GroupScheme.AlgebraicFundamentalGroup

universe u

/-- The normalized torus isomorphism extends naturally to the simply connected
quotient for reductive groups. The localization square commutes and its
cocharacter row is exact at the direct sum. -/
def ReductiveDualityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F) (hS : S.Admissible ιF) (ξ : BandH2 ιF), ξ.IsCanonical S →
    ∀ E : PExtension ιF, E.Represents ξ →
      (∃ T : TorusFamily E, T.Natural ∧ T.Ordinary ∧ T.Band ∧ T.Localizes ∧
        ∃ I : ReductiveFamily E, I.Natural ∧ I.ExtendsTorus hS T ∧ I.Localizes) ∧
      ∀ (X : ReductiveObject F) (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q),
        ReductiveExact ιF h a

end Langlands.Endoscopy.Rigid.Global
