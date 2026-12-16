import Langlands.Ngo.GoodCharacteristic
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.StabilizerCenter
import Langlands.GroupScheme.StabilizerTransport
import Mathlib.Topology.KrullDimension

/-! # The centre and components of a regular centralizer -/

noncomputable section

universe u
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

section
variable {S : Scheme.{u}} {G Z : GroupScheme S} {V T : Over S}

/-- The map on connected components induced by the centre map over a family.
Over an algebraically closed field these are the geometric components. -/
def centerToFibreComponents (b : SchemeAction G V) (x : T ⟶ V) (z : Z ⟶ G)
    (hz : IsSchemeTheoreticCenter z) (hb : center G ≤ b.kernel) :
    _root_.ConnectedComponents ((GroupScheme.baseChange T.hom).obj Z).X.left →
      _root_.ConnectedComponents (fibreGroup b x).X.left :=
  (centerToFibre b x z hz hb).hom.hom.left.continuous.connectedComponentsMap

end

local instance baseChangeAffine {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- Ngô, Corollary 2.3.2, for split groups and for forms after geometric
base change. The rank and characteristic bound can be read off a pinning
over the ground field or over the geometric field. -/
def RegularCentralizerComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (b : SchemeAction G (Lie.vectorScheme G)),
    Lie.RepresentsAdjoint G b →
    ∃ hb : center G ≤ b.kernel, ∀ {Z : GroupScheme (Spec (CommRingCat.of k))}
      (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
      (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
      (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Lie.vectorScheme G),
      let P := fun r : ℕ =>
        topologicalKrullDim (fibreGroup b x).X.left = (r : WithBot ℕ∞) →
          Function.Surjective (centerToFibreComponents b x z hz hb)
      (∀ p : SplitPinning G, GoodCharacteristic k p.base →
        P (Module.finrank ℤ (characterLattice p.torus))) ∧
      (∀ p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G),
        GoodCharacteristic K p.base → P (Module.finrank ℤ (characterLattice p.torus)))

end Langlands.Ngo

#check Langlands.Ngo.RegularCentralizerComponentsStatement
#print axioms Langlands.Ngo.RegularCentralizerComponentsStatement
