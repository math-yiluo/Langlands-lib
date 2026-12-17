import Langlands.AlgebraicGeometry.ProEtaleGeometricEvaluation
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.Category

/-! # Comparing geometric pro-étale stalks with evaluation over a field -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale
open CategoryTheory.GrothendieckTopology.Point

namespace Langlands.AlgebraicGeometry

namespace ProEtaleEvaluation

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ X)

local notation "S" => Spec (CommRingCat.of K)
local notation "Φ" => geometricProEtalePoint (𝟙 S)

private def sectionOfLift (V : (S).ProEt) (x : (Φ).fiber.obj V) : ProEt.mk (𝟙 S) ⟶ V :=
  MorphismProperty.Over.homMk x.down.left (Over.w x.down)

private def identityLift : (Φ).fiber.obj (ProEt.mk (𝟙 S)) :=
  ⟨Over.homMk (𝟙 _) (Category.id_comp _)⟩

private theorem map_identityLift (V : (S).ProEt) (x : (Φ).fiber.obj V) :
    (Φ).fiber.map (sectionOfLift V x) (identityLift (K := K)) = x := by
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact Category.id_comp x.down.left

variable (A : Type v) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

/-- Restriction to each marked section descends to the stalk. Taking the
germ at the identity section inverts this map. -/
private def fieldIsoApp (P : Sheaf (ProEt.topology S) A) :
    (Φ).sheafFiber.obj P ≅ P.obj.obj (op (ProEt.mk (𝟙 S))) where
  hom := (Φ).presheafFiberDesc (P := P.obj) (fun V x => P.obj.map (sectionOfLift V x).op)
    (by
      intro U V f x
      rw [← Functor.map_comp, ← op_comp]
      rfl)
  inv := (Φ).toPresheafFiber _ (identityLift (K := K)) P.obj
  hom_inv_id := by
    apply (Φ).presheafFiber_hom_ext (P := P.obj)
    intro V x
    rw [← Category.assoc, @toPresheafFiber_presheafFiberDesc, toPresheafFiber_w,
      map_identityLift]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    rw [@toPresheafFiber_presheafFiberDesc]
    exact P.obj.map_id _

private def fieldIso :
    (Φ).sheafFiber (A := A) ≅ sheafToPresheaf (ProEt.topology S) A ⋙
      (evaluation _ A).obj (op (ProEt.mk (𝟙 S))) :=
  Iso.symm (NatIso.ofComponents (fun P => (fieldIsoApp A P).symm) (by
    intro P Q f
    exact ((Φ).toPresheafFiber_naturality f.hom _ (identityLift (K := K))).symm))

local instance : RepresentablyFlat (proEtaleBaseChange t) :=
  flat_of_preservesFiniteLimits _

local instance : InitiallySmall.{u + 1} (proEtaleBaseChange t ⋙ (Φ).fiber).Elements :=
  initiallySmall_of_essentiallySmall _

local notation "Ψ" => comap Φ (proEtaleBaseChange t) (proEtaleBaseChangeCoverPreserving t)

/-- Lifts over `X` correspond to sections over `S` by the pullback property. -/
private def liftEquiv (U : X.ProEt) :
    (geometricProEtalePoint t).fiber.obj U ≃ (Ψ).fiber.obj U where
  toFun x := ⟨Over.homMk (geometricProEtaleSection t U x.down).left
    (MorphismProperty.Over.w _)⟩
  invFun y := ⟨Over.homMk (y.down.left ≫ pullback.fst U.hom t) (by
    change (y.down.left ≫ pullback.fst U.hom t) ≫ U.hom = t
    have hy : y.down.left ≫ pullback.snd U.hom t = 𝟙 S := Over.w y.down
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy]
    exact Category.id_comp t)⟩
  left_inv x := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  right_inv y := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w y.down).symm

private def pointIso : geometricProEtalePoint t ≅ Ψ :=
  isoMk (NatIso.ofComponents (fun U => (liftEquiv t U).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst V.hom t =
        (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst V.hom t
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · change pullback.lift _ _ _ ≫ pullback.snd V.hom t =
        (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd V.hom t
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]))

/-- The skyscraper for `Ψ` is the direct image of the skyscraper for `Φ`. -/
private def baseChangeIso :
    (Ψ).sheafFiber (A := A) ≅ upperStar A t ⋙ (Φ).sheafFiber :=
  (Ψ).skyscraperSheafAdjunction.leftAdjointUniq
    ((upperStarLowerStarAdjunction A t).comp (Φ).skyscraperSheafAdjunction)

private lemma baseChangeIso_germ (P : Sheaf (ProEt.topology X) A) (U : X.ProEt)
    (x : (Ψ).fiber.obj U) :
    (Ψ).toPresheafFiber U x P.obj ≫ (baseChangeIso t A).hom.app P =
      ((upperStarLowerStarAdjunction A t).unit.app P).hom.app (op U) ≫
        (Φ).toPresheafFiber ((proEtaleBaseChange t).obj U) x ((upperStar A t).obj P).obj := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Ψ).skyscraperSheafAdjunction
    ((upperStarLowerStarAdjunction A t).comp (Φ).skyscraperSheafAdjunction) P
  -- Project the equality of units to the factor of the skyscraper indexed by `x`.
  have h' := NatTrans.congr_app (Sheaf.hom_ext_iff.1 h) (op U) =≫
    Limits.Pi.π (fun _ : (Ψ).fiber.obj U => (Φ).sheafFiber.obj ((upperStar A t).obj P)) x
  have h'' : (Ψ).toPresheafFiber U x P.obj ≫ (baseChangeIso t A).hom.app P =
      ((upperStarLowerStarAdjunction A t).unit.app P).hom.app (op U) ≫
        ((Φ).skyscraperSheafAdjunction.unit.app ((upperStar A t).obj P)).hom.app
          (op ((proEtaleBaseChange t).obj U)) ≫
        Limits.Pi.π (fun _ : (Ψ).fiber.obj U => (Φ).sheafFiber.obj ((upperStar A t).obj P)) x := by
    simp [-Adjunction.unit_leftAdjointUniq_hom_app] at h'
    exact h'
  rw [h'']
  congr 1
  exact (Φ).skyscraperSheafAdjunction_unit_app_hom_app_π _ _ _

private lemma fieldIso_germ (P : Sheaf (ProEt.topology S) A)
    (V : (S).ProEt) (x : (Φ).fiber.obj V) :
    (Φ).toPresheafFiber V x P.obj ≫ (fieldIso A).hom.app P =
      P.obj.map (sectionOfLift V x).op := by
  simp only [fieldIso, Iso.symm_hom, NatIso.ofComponents_inv_app, Iso.symm_inv, fieldIsoApp,
    toPresheafFiber_presheafFiberDesc]

end ProEtaleEvaluation

open ProEtaleEvaluation

set_option backward.isDefEq.respectTransparency false in
/-- The geometric pro-étale stalk is naturally isomorphic to sections of the
inverse image over the field, with germs given by restriction along lifts. -/
theorem proEtaleGeometricEvaluation : ProEtaleGeometricEvaluationStatement.{u,v} := by
  intro A _ _ _ X K _ _ t
  refine ⟨sheafFiberIso (pointIso t) ≪≫ baseChangeIso t A ≪≫
    Functor.isoWhiskerLeft (upperStar A t) (fieldIso A), ?_⟩
  intro P U x
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app]
  rw [← Category.assoc, show (sheafFiberIso (pointIso t)).hom =
    (sheafFiberIso (pointIso t).symm).inv from rfl, toPresheafFiber_sheafFiberIso_inv_app,
    ← Category.assoc, baseChangeIso_germ, Category.assoc, fieldIso_germ]
  rfl

end Langlands.AlgebraicGeometry
