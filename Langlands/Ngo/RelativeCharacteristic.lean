import Langlands.Ngo.RelativeLieTwist
import Langlands.Ngo.KostantSection
import Langlands.GroupScheme.Lie.RelativeVectorAffineProof
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.Lie.VectorMapProof

/-! # The characteristic map in a relative Lie chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Ngo

namespace TwistedGroup

variable {S U : Scheme.{u}} {G : GroupScheme S} (f : U ⟶ S) (V : RelativeVector G)
  (W : RelativeVector ((GroupScheme.baseChange f).obj G))

/-- Relative Lie comparison along a morphism of bases. -/
def liePullback : W.X ≅ (Over.pullback f).obj V.X :=
  ((relativeVectorBaseChange.2.1 f V).2 W).choose

theorem liePullback_spec : IsRelativeVectorBaseChange f V W (liePullback f V W) :=
  ((relativeVectorBaseChange.2.1 f V).2 W).choose_spec.1

theorem liePullback_equivariant :
    PullEquivariant f V.adjointAction W.adjointAction (liePullback f V W) :=
  ((relativeVectorBaseChange.2.1 f V).2 W).choose_spec.2.2

/-- Automorphisms of the group act on this comparison by their differentials. -/
@[reassoc] theorem liePullback_natural (g : Aut G) :
    (lieIso W ((GroupScheme.baseChange f).mapAut G g)).hom ≫ (liePullback f V W).hom =
      (liePullback f V W).hom ≫ (Over.pullback f).map (lieIso V g).hom := by
  let h := (GroupScheme.baseChange f).mapAut G g
  apply ((Over.mapPullbackAdj f).homEquiv W.X V.X).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply (V.points _).injective
  apply Subtype.ext
  rw [lieIso_spec V g]
  apply Over.OverMorphism.ext
  have hu := lieIso_spec W h W.X (𝟙 _)
  have hv := liePullback_spec f V W W.X (𝟙 _)
  rw [Category.id_comp] at hu hv
  rw [liePullback_spec f V W, hu, Over.comp_left, Over.comp_left, hv]
  change (_ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _ = _
  rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc]

end TwistedGroup

open TwistedGroup

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (V : RelativeVector G)

/-- The comparison with the symmetric algebra model of the Lie scheme. -/
def affineLieChart : vectorScheme G ≅ V.X :=
  ((relativeVectorAffine.2 G).2 V).choose

theorem affineLieChart_spec : IsRelativeVectorChart V (affineLieChart V) :=
  ((relativeVectorAffine.2 G).2 V).choose_spec.1

theorem affineLieChart_natural (g : Aut G) :
    (affineLieChart V).hom ≫ (lieIso V g).hom =
      vectorMap g.asIso.hom ≫ (affineLieChart V).hom := by
  apply vectorScheme_hom_ext
  intro A _ _ x
  rw [← Category.assoc, ← Category.assoc, vectorPoints_vectorMap]
  apply (V.points _).injective
  apply Subtype.ext
  rw [lieIso_spec]
  apply Over.OverMorphism.ext
  let _ := relativeVectorAffine.1 A
  apply (cancel_epi (affineThickeningMap A)).mp
  rw [Over.comp_left, ← Category.assoc, affineLieChart_spec, affineLieChart_spec]
  rfl

theorem affineLieChart_adjoint {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X)
    (x : T ⟶ V.X) :
    V.adjointAction.act g x ≫ (affineLieChart V).inv =
      (adjointAction G).act g (x ≫ (affineLieChart V).inv) := by
  apply (cancel_mono (affineLieChart V).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  symm
  exact (((relativeVectorAffine.2 G).2 V).choose_spec.2.2 (adjointAction G)
    (vectorActions G).adjoint_spec T g (x ≫ (affineLieChart V).inv)).trans
      (by change V.adjointAction.act _ (_ ≫ (affineLieChart V).hom) = _
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

variable {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
  (W : RelativeVector ((GroupScheme.baseChange f).obj G))

/-- Identify the relative Lie scheme with the pullback of the split vector scheme. -/
def splitLieChart : W.X ≅ (Over.pullback f).obj (vectorScheme G) :=
  liePullback f V W ≪≫ (Over.pullback f).mapIso (affineLieChart V).symm

@[reassoc] theorem splitLieChart_natural (g : Aut G) :
    (lieIso W ((GroupScheme.baseChange f).mapAut G g)).hom ≫ (splitLieChart V f W).hom =
      (splitLieChart V f W).hom ≫ (Over.pullback f).map (vectorMap g.asIso.hom) := by
  have hi : (lieIso V g).hom ≫ (affineLieChart V).inv =
      (affineLieChart V).inv ≫ vectorMap g.asIso.hom := by
    apply (cancel_epi (affineLieChart V).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, affineLieChart_natural,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [splitLieChart, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    liePullback_natural_assoc, Category.assoc, ← Functor.map_comp, hi]

theorem splitLieChart_adjoint {T : Over S}
    (g : T ⟶ ((GroupScheme.baseChange f).obj G).X) (x : T ⟶ W.X) :
    ((Over.mapPullbackAdj f).homEquiv T (vectorScheme G)).symm
      (W.adjointAction.act g x ≫ (splitLieChart V f W).hom) =
    (adjointAction G).act (baseChangePointsEquiv f G T g)
      (((Over.mapPullbackAdj f).homEquiv T (vectorScheme G)).symm
        (x ≫ (splitLieChart V f W).hom)) := by
  simp only [splitLieChart, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    liePullback_equivariant f V W T, pullAction_apply, affineLieChart_adjoint]

variable {Z : Over (Spec (CommRingCat.of k))}
  (χ : vectorScheme G ⟶ Z) (ε : Z ⟶ vectorScheme G)

/-- Base change of the characteristic map in a relative Lie model. -/
def relativeCharacteristic : W.X ⟶ (Over.pullback f).obj Z :=
  (splitLieChart V f W).hom ≫ (Over.pullback f).map χ

/-- Base change of the section in the same model. -/
def relativeSection : (Over.pullback f).obj Z ⟶ W.X :=
  (Over.pullback f).map ε ≫ (splitLieChart V f W).inv

theorem relativeSection_comp (h : ε ≫ χ = 𝟙 _) :
    relativeSection V f W ε ≫ relativeCharacteristic V f W χ = 𝟙 _ := by
  rw [relativeSection, relativeCharacteristic, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, h, (Over.pullback f).map_id]

theorem relativeCharacteristic_natural (g : Aut G) (d : Z ⟶ Z)
    (h : vectorMap g.asIso.hom ≫ χ = χ ≫ d) :
    (lieIso W ((GroupScheme.baseChange f).mapAut G g)).hom ≫ relativeCharacteristic V f W χ =
      relativeCharacteristic V f W χ ≫ (Over.pullback f).map d := by
  rw [relativeCharacteristic, splitLieChart_natural_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h]

theorem relativeSection_natural (g : Aut G) (d : Z ⟶ Z)
    (h : d ≫ ε = ε ≫ vectorMap g.asIso.hom) :
    (Over.pullback f).map d ≫ relativeSection V f W ε =
      relativeSection V f W ε ≫ (lieIso W ((GroupScheme.baseChange f).mapAut G g)).hom := by
  apply (cancel_mono (splitLieChart V f W).hom).mp
  simp only [relativeSection, Category.assoc, splitLieChart_natural, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp, h]

theorem IsCharacteristicMap.relative_adjoint {p : SplitPinning G}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum} (h : IsCharacteristicMap p χ)
    {T : Over S} (g : T ⟶ ((GroupScheme.baseChange f).obj G).X) (x : T ⟶ W.X) :
    W.adjointAction.act g x ≫ relativeCharacteristic V f W χ =
      x ≫ relativeCharacteristic V f W χ := by
  apply ((Over.mapPullbackAdj f).homEquiv T (toralBase k p.rootDatum)).symm.injective
  rw [relativeCharacteristic, ← Category.assoc, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm,
    splitLieChart_adjoint]
  rw [SchemeAction.act, Category.assoc, h.adjoint_hom (adjointAction G)
    (vectorActions G).adjoint_spec, ← Category.assoc, lift_snd]

end
end Langlands.Ngo
