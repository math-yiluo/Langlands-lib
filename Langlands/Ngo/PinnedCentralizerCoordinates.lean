import Langlands.Ngo.PinnedCharacteristic
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.GroupScheme.SectionFunctorialityProof

/-! # Equivariance of the regular centralizer comparison in pinned coordinates -/

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.AffinePoints

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

/-- Differentiating an endomorphism intertwines the adjoint actions on all tests. -/
theorem vectorMap_adjointAction (α : G ⟶ G)
    {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X) (x : T ⟶ vectorScheme G) :
    (adjointAction G).act (g ≫ α.hom.hom) (x ≫ vectorMap α) =
      (adjointAction G).act g x ≫ vectorMap α := by
  apply over_hom_ext (R := k)
  intro A _ _ w
  have h (t : Lie.AffinePoints G A) (ξ : Additive (lieKernel G A)) :
      (adjointAction G).act (t ≫ α.hom.hom) (vectorPoints G A ξ ≫ vectorMap α) =
        (adjointAction G).act t (vectorPoints G A ξ) ≫ vectorMap α := by
    rw [adjointAction_act_vectorPoints, vectorPoints_vectorMap, vectorPoints_vectorMap,
      adjointAction_act_vectorPoints, SplitExistence.targetMapLinear_adjoint]
  obtain ⟨ξ, hξ⟩ := (vectorPoints G A).surjective (w ≫ x)
  rw [SchemeAction.naturality, ← Category.assoc w g, ← Category.assoc w x,
    ← Category.assoc w ((adjointAction G).act g x), SchemeAction.naturality]
  specialize h (w ≫ g) ξ
  rw [hξ] at h
  exact h

theorem IsKostantSection.pinned_retraction (hε : IsKostantSection p χ ε)
    (hχ : IsCharacteristicMap p χ) (hc : GoodCharacteristic k p.base)
    (d : p.basedRootDatumAut) :
    vectorMap (p.basedRootDatumAutLift d).asIso.hom ≫ χ ≫ ε =
      χ ≫ ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom := by
  rw [← Category.assoc, hχ.pinned d, Category.assoc, hε.pinned hχ hc d]

set_option maxHeartbeats 600000 in
/-- The extension commutes with the simultaneous action on the group and its Lie scheme. -/
theorem pinned_sectionAt (hc : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    {f : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
      universalCentralizer (adjointAction G)}
    (hf : IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) f)
    (d : p.basedRootDatumAut) {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ vectorScheme G) (g : T ⟶ G.X)
    (hg : (adjointAction G).act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    let α := (p.basedRootDatumAutLift d).asIso.hom
    ∃ hg' : (adjointAction G).act (g ≫ α.hom.hom) ((x ≫ vectorMap α) ≫ χ ≫ ε) =
        (x ≫ vectorMap α) ≫ χ ≫ ε,
      sectionAt (adjointAction G) χ ε f (x ≫ vectorMap α) (g ≫ α.hom.hom) hg' =
        sectionAt (adjointAction G) χ ε f x g hg ≫ α.hom.hom := by
  let b := adjointAction G
  have hb : RepresentsAdjoint G b := (vectorActions G).adjoint_spec
  obtain ⟨hsm, _, _, _, _, he⟩ := regularCentralizerComparison k G p hc b hb χ hχ ε hε
  have h := (regularOrbit k G p hc b hb χ hχ ε hε).2
  obtain ⟨hqc, hdom⟩ := lieSectionOrbit_properties p b χ ε h.smooth
  have : Smooth (fibreGroup b ε).X.hom := hsm
  let α := (p.basedRootDatumAutLift d).asIso.hom
  exact sectionFunctoriality b χ ε (lieRegular p b) (hχ.adjoint_hom b hb) hε.1 h.1
    f hf (he f hf) α (vectorMap α) (vectorMap_adjointAction α)
    (hε.pinned_retraction hχ hc d) x g hg

end Langlands.Ngo
