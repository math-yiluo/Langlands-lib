import Langlands.Ngo.Nonstandard.CapPullSections
import Langlands.Ngo.Nonstandard.FieldGerm
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GermComp

/-! # Pulling sections through a composite and evaluating their germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard.capSections
open Geometry.Perverse

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The comparison of composite module pullbacks carries the pullback unit
into the two successive units, up to the composition of pushforwards. -/
lemma pullUnit_comp (c : Z ⟶ Y) (g : Y ⟶ X) (N : Modules ℓ X) :
    pullUnit (c ≫ g) N ≫ (c ≫ g)_*[Ab.{u+1}].map
        ((CondensedRing.upperStarComp Λ c g).hom.app N).hom =
      pullUnit g N ≫ (g)_*[Ab.{u+1}].map (pullUnit c ((g)^*⟦Λ⟧.obj N)) ≫
        (lowerStarComp Ab.{u+1} c g).hom.app ((c)^*⟦Λ⟧.obj ((g)^*⟦Λ⟧.obj N)).X := by
  let t := CondensedRing.upperStarUnitHom Λ g N
  let w := CondensedRing.upperStarUnitHom Λ c ((g)^*⟦Λ⟧.obj N)
  have h : t ≫ pullUnit c ((g)^*⟦Λ⟧.obj N) =
      (upperStarLowerStarAdjunction Ab.{u+1} c).unit.app ((g)^*[Ab.{u+1}].obj N.X) ≫
        (c)_*[Ab.{u+1}].map ((c)^*[Ab.{u+1}].map t ≫ w) := by
    rw [Functor.map_comp]
    exact (upperStarLowerStarAdjunction Ab.{u+1} c).unit.naturality_assoc t
      ((c)_*[Ab.{u+1}].map w)
  conv_lhs =>
    rw [pullUnit, Category.assoc, ← Functor.map_comp,
      CondensedRing.upperStarUnitHom_upperStarComp_hom_app_hom, Functor.map_comp,
      ← Category.assoc, upperStarLowerStarAdjunction_unit_app_comp_map_upperStarComp,
      Category.assoc, Category.assoc, ← (lowerStarComp Ab.{u+1} c g).hom.naturality,
      Functor.comp_map, ← Category.assoc _ _ ((lowerStarComp Ab.{u+1} c g).hom.app _),
      ← Functor.map_comp, ← h, Functor.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm

/-- Restriction to a lift after pulling back the section computes the field germ. -/
lemma fieldGerm_eq {K : Type u} [Field K] [IsAlgClosed K] (c : Spec (CommRingCat.of K) ⟶ X)
    (N : Modules ℓ X) (V : X.ProEt) (b : Spec (CommRingCat.of K) ⟶ V.left) (hb : b ≫ V.hom = c)
    (m : N.X.obj.obj (op V)) :
    fieldGerm c N V b hb m =
      ((c)^*⟦Λ⟧.obj N).X.obj.map (overLift V b hb).op (pullSection c N V m) := by
  exact ConcreteCategory.congr_hom
    ((CondensedRing.upperStarUnitHom Λ c N).hom.naturality (overLift V b hb).op)
    (((upperStarLowerStarAdjunction Ab.{u+1} c).unit.app N.X).hom.app (op V) m)

lemma overLift_comp (c : Z ⟶ Y) (g : Y ⟶ X) (V : X.ProEt)
    (b : Z ⟶ V.left) (hb : b ≫ V.hom = c ≫ g) :
    overLift V b hb ≫ (MorphismProperty.Over.pullbackComp c g).hom.app V =
      overLift ((proEtaleBaseChange g).obj V) (pullback.lift b c hb)
        (show pullback.lift b c hb ≫ pullback.snd V.hom g = c from pullback.lift_snd _ _ _) := by
  refine MorphismProperty.Over.Hom.ext ?_
  erw [MorphismProperty.Comma.comp_left]
  simp only [overLift, MorphismProperty.Over.homMk_hom, Over.homMk_left,
    MorphismProperty.Over.pullbackComp_hom_app_left]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.map_id, Category.id_comp, pullback.lift_fst,
        pullback.lift_snd]
      erw [pullbackLeftPullbackSndIso_inv_fst_snd, pullback.lift_snd_assoc, Category.id_comp]
  · simp

/-- On a pointed neighbourhood the composite comparison changes the lift
by pairing it with the map into the intermediate scheme. -/
lemma pullSection_comp (c : Z ⟶ Y) (g : Y ⟶ X) (N : Modules ℓ X) (V : X.ProEt)
    (b : Z ⟶ V.left) (hb : b ≫ V.hom = c ≫ g) :
    pullSection (c ≫ g) N V ≫ ((c ≫ g)^*⟦Λ⟧.obj N).X.obj.map (overLift V b hb).op ≫
        ((CondensedRing.upperStarComp Λ c g).hom.app N).hom.hom.app (op (ProEt.mk (𝟙 Z))) =
      pullSection g N V ≫ pullSection c ((g)^*⟦Λ⟧.obj N) ((proEtaleBaseChange g).obj V) ≫
        ((c)^*⟦Λ⟧.obj ((g)^*⟦Λ⟧.obj N)).X.obj.map
          (overLift ((proEtaleBaseChange g).obj V) (pullback.lift b c hb)
            (show pullback.lift b c hb ≫ pullback.snd V.hom g = c from pullback.lift_snd _ _ _)).op := by
  have e := congrArg (fun f => f.hom.app (op V)) (pullUnit_comp c g N)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    lowerStar_map_hom_app', lowerStarComp_hom_app_hom_app] at e
  have hn := ((CondensedRing.upperStarComp Λ c g).hom.app N).hom.hom.naturality
    (overLift V b hb).op
  erw [hn, reassoc_of% e]
  rw [← overLift_comp c g V b hb, op_comp, Functor.map_comp]
  rfl

/-- Evaluate the module comparison for two successive pullbacks at the field. -/
def fieldBaseIso (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsAlgClosed K]
    (c : Spec (CommRingCat.of K) ⟶ Y) (g : Y ⟶ X) :
    (c ≫ g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber K ℓ ≅
      (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ (c)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber K ℓ :=
  Functor.isoWhiskerRight (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) c g)
    (fieldFiber K ℓ) ≪≫ Functor.associator _ _ _

/-- The fibre of the comparison for composite pullbacks takes a germ
to the germ of the pulled section. -/
lemma fieldGerm_comp {K : Type u} [Field K] [IsAlgClosed K] (c : Spec (CommRingCat.of K) ⟶ Y)
    (g : Y ⟶ X) (N : Modules ℓ X) (V : X.ProEt) (b : Spec (CommRingCat.of K) ⟶ V.left)
    (hb : b ≫ V.hom = c ≫ g) (m : N.X.obj.obj (op V)) :
    (fieldBaseIso ℓ c g).hom.app N
      (fieldGerm (c ≫ g) N V b hb m) =
    fieldGerm c ((g)^*⟦Λ⟧.obj N) ((proEtaleBaseChange g).obj V) (pullback.lift b c hb)
      (show pullback.lift b c hb ≫ pullback.snd V.hom g = c from pullback.lift_snd _ _ _)
      (pullSection g N V m) := by
  rw [fieldGerm_eq, fieldGerm_eq]
  exact ConcreteCategory.congr_hom (pullSection_comp c g N V b hb) m

end Langlands.Ngo.Nonstandard.capSections
