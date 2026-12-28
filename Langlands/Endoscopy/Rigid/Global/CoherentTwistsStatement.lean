import Langlands.Endoscopy.Rigid.Global.CoherentRealization

/-! # Coherent global rigidification of inner isomorphisms

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §4.3, using Lemma 3.6.1 and localization in §3.6.
-/

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The canonical class exists and on each representative gerbe every inner
isomorphism admits a coherent rigidification. For a fixed lift, arbitrary changes
of the localizing maps give isomorphic local twists at every place. -/
def CoherentTwistsStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ιF → ∃ ξ : BandH2 ιF, ξ.IsCanonical S ∧
      ∀ E : PExtension ιF, E.Represents ξ → ∀ W : LocalExtensions F, W.IsCanonical →
      ∀ (G H : GroupScheme (Spec (CommRingCat.of F))) (B : CoverDiagram G)
        (hH : IsConnectedReductive H) (ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F)))
        (hψ : IsGeometricInner ψ),
        Nonempty (B.Family hH hψ E W) ∧
          ∀ (t : B.Family hH hψ E W) (L : ∀ v, LocalizingMap v E (W v)) (v : Place F),
            (B.localTwist hH hψ t v).IsIsomorphic
              (B.localTwist hH hψ { t with maps := L } v)

end Langlands.Endoscopy.Rigid.Global
