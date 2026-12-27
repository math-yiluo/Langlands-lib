import Langlands.Endoscopy.Rigid.Global.OrdinaryNormalization
import Langlands.Endoscopy.Rigid.Global.BandNormalization
import Langlands.Endoscopy.Rigid.Global.CanonicalGerbe

/-! # Global rigid Tate–Nakayama duality for tori

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, Theorem 3.7.3, with both diagrams.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

/-- The first diagram characterizes the natural isomorphism. The same
isomorphism commutes with localization at every place. -/
def TorusDualityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ιF → ∀ ξ : BandH2 ιF, ξ.IsCanonical S →
    ∀ E : PExtension ιF, E.Represents ξ →
      ∃ I : TorusFamily E, I.Natural ∧ I.Ordinary ∧ I.Band ∧
        (∀ J : TorusFamily E, J.Natural → J.Ordinary → J.Band → J = I) ∧ I.Localizes

end Langlands.Endoscopy.Rigid.Global
