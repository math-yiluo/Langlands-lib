/-
The construction of the geometric pro-étale point is adapted from weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/AlgebraicGeometry/ProEtale/Comparison/ProEtaleComparisonStalk.lean`,
Copyright (c) 2026 Bin Wu, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 3 December 2026, to expose the point and compare the
étale and pro-étale stalks compatibly with the comparison unit on germs.
-/
import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.ProEtale.Comparison.ProEtaleComparisonStalk
import WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison
import WeilConjectures.SixFunctors.ProEtale.Comparison.Flat
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.Comap

/-!
# Comparison of étale and pro-étale geometric germs

The geometric point of the pro-étale site restricts to the étale geometric
point after a universe lift. The resulting comparison of stalks sends an étale
germ to the pro-étale germ of the image of its section under the comparison unit.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale
open CategoryTheory.GrothendieckTopology.Point

namespace Langlands.AlgebraicGeometry

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (t : Spec (.of Ω) ⟶ X)

/-- A covering sieve of a pro-étale object has a member through which a given geometric
point of the object lifts. -/
private theorem geometricProEtale_cover_lift {V : X.ProEt} (R : Sieve V)
    (hR : R ∈ ProEt.topology X V) (v : Spec (.of Ω) ⟶ V.left) :
    ∃ (W : X.ProEt) (g : W ⟶ V) (_ : R g) (w : Spec (.of Ω) ⟶ W.left),
      w ≫ g.left = v := by
  obtain ⟨S, hS, hSR⟩ := ProEt.mem_topology_iff.1 hR
  obtain ⟨ι, Z, f, rfl⟩ := S.exists_eq_ofArrows
  have hS' : Presieve.ofArrows (fun i ↦ (Z i).left) (fun i ↦ (f i).left) ∈
      proetalePrecoverage V.left := by
    simp only [ProEt.mem_precoverage_iff, Presieve.map_ofArrows] at hS
    exact hS
  have hb := Precoverage.mem_coverings_of_isPullback (fun i ↦ (f i).left) hS' v
    (fun i ↦ pullback.snd (f i).left v) (fun i ↦ pullback.fst (f i).left v)
    (fun i ↦ (IsPullback.of_hasPullback (f i).left v).flip)
  obtain ⟨i, z, hz⟩ :=
    ((ofArrows_mem_precoverage_iff _).1 (propQCPrecoverage_le_precoverage _ hb)).1
      (IsLocalRing.closedPoint Ω)
  have : WeaklyEtale (f i).left :=
    ((ofArrows_mem_precoverage_iff _).1 (propQCPrecoverage_le_precoverage _ hS')).2 i
  obtain ⟨σ, hσ⟩ := exists_comp_eq_id_of_weaklyEtale
    (pullback.snd (f i).left v) z
  refine ⟨Z i, f i, hSR _ _ ⟨i⟩, σ ≫ pullback.fst (f i).left v, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hσ, Category.id_comp]

/-- The pro-étale point with fibre the lifts of the geometric point. -/
def geometricProEtalePoint : (ProEt.topology X).Point.{u + 1} where
  fiber := (ProEt.forget X ⋙ coyoneda.obj (op (Over.mk t))) ⋙ uliftFunctor.{u + 1}
  isCofiltered := by
    have : IsCofiltered (ProEt.forget X ⋙ coyoneda.obj (op (Over.mk t))).Elements :=
      Functor.isCofiltered_elements _
    exact .of_equivalence (Functor.Elements.uliftEquivalence.{u + 1}
      (ProEt.forget X ⋙ coyoneda.obj (op (Over.mk t)))).symm
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective R hR x := by
    obtain ⟨W, g, hg, w, hw⟩ := geometricProEtale_cover_lift R hR x.down.left
    refine ⟨W, g, hg, ULift.up (Over.homMk w ?_), ?_⟩
    · change w ≫ W.hom = t
      rw [← MorphismProperty.Over.w g, ← Category.assoc, hw]
      exact Over.w x.down
    · apply ULift.ext
      apply Over.OverMorphism.ext
      exact hw

set_option backward.isDefEq.respectTransparency false in
local instance : InitiallySmall.{u + 1}
    (Scheme.toProEt X ⋙ (geometricProEtalePoint t).fiber).Elements := by
  change InitiallySmall.{u + 1} ((pointSmallEtale t).ulift.{u + 1}).fiber.Elements
  infer_instance

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The pullback of sheaves along the inclusion of the étale site into the pro-étale
site is the comparison functor, by uniqueness of left adjoints. -/
private def sheafPullbackComparisonIso :
    (Scheme.toProEt X).sheafPullback (ModuleCat.{u + 1} Λ) X.smallEtaleTopology
        (ProEt.topology X) ≅ comparisonUpperStar (ModuleCat.{u + 1} Λ) X :=
  ((Scheme.toProEt X).sheafAdjunctionContinuous (ModuleCat.{u + 1} Λ) X.smallEtaleTopology
    (ProEt.topology X)).leftAdjointUniq (comparisonAdjunction (ModuleCat.{u + 1} Λ) X)

set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the two stalk functors on an étale sheaf of modules. -/
def etaleToProEtaleGeometricStalkIso :
    (pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} Λ) ≅
      comparisonUpperStar (ModuleCat.{u + 1} Λ) X ⋙ (geometricProEtalePoint t).sheafFiber :=
  ((pointSmallEtale t).uliftSheafFiberIso.{u + 1} (ModuleCat.{u + 1} Λ)).symm ≪≫
    (Iso.refl _ : ((pointSmallEtale t).ulift.{u + 1}).sheafFiber (A := ModuleCat.{u + 1} Λ) ≅
      ((geometricProEtalePoint t).comap (Scheme.toProEt X)
        (coverPreserving_toProEt X)).sheafFiber) ≪≫
    (geometricProEtalePoint t).sheafFiberComapIso (Scheme.toProEt X) (coverPreserving_toProEt X)
      (ModuleCat.{u + 1} Λ) ≪≫
    Functor.isoWhiskerRight (sheafPullbackComparisonIso Λ) (geometricProEtalePoint t).sheafFiber

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The comparison of stalks sends an étale germ to the germ of the section
obtained by applying the unit of étale-to-pro-étale comparison. -/
theorem etaleToProEtaleGeometricStalkIso_germ
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (P : X.Etale) (w : (pointSmallEtale t).fiber.obj P) :
    (pointSmallEtale t).toPresheafFiber P w F.obj ≫ (etaleToProEtaleGeometricStalkIso t Λ).hom.app F =
      ((comparisonAdjunction (ModuleCat.{u + 1} Λ) X).unit.app F).hom.app (op P) ≫
        (geometricProEtalePoint t).toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj F).obj := by
  let Φ := geometricProEtalePoint t
  let adj := (Scheme.toProEt X).sheafAdjunctionContinuous (ModuleCat.{u + 1} Λ)
    X.smallEtaleTopology (ProEt.topology X)
  let e := sheafPullbackComparisonIso (X := X) Λ
  let c := Φ.sheafFiberComapIso (Scheme.toProEt X) (coverPreserving_toProEt X)
    (ModuleCat.{u + 1} Λ)
  have h := (pointSmallEtale t).toPresheafFiber_uliftSheafFiberIso_hom_app
    (ModuleCat.{u + 1} Λ) F P w
  have h₂ : ((pointSmallEtale t).ulift.{u + 1}).toPresheafFiber P (ULift.up w) F.obj ≫
      c.hom.app F = (adj.unit.app F).hom.app (op P) ≫
        Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
          (((Scheme.toProEt X).sheafPullback (ModuleCat.{u + 1} Λ) X.smallEtaleTopology
            (ProEt.topology X)).obj F).obj :=
    Φ.toPresheafFiber_sheafFiberComapIso_hom_app
      (Scheme.toProEt X) (coverPreserving_toProEt X) (ModuleCat.{u + 1} Λ) F P (ULift.up w)
  have h₃ := Φ.toPresheafFiber_naturality (e.hom.app F).hom ((Scheme.toProEt X).obj P)
    (ULift.up w)
  have h₄ := Adjunction.unit_leftAdjointUniq_hom_app adj
    (comparisonAdjunction (ModuleCat.{u + 1} Λ) X) F
  have hA : (pointSmallEtale t).toPresheafFiber P w F.obj ≫
      ((pointSmallEtale t).uliftSheafFiberIso.{u + 1} (ModuleCat.{u + 1} Λ)).inv.app F ≫
        c.hom.app F = (adj.unit.app F).hom.app (op P) ≫
        Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
          (((Scheme.toProEt X).sheafPullback (ModuleCat.{u + 1} Λ) X.smallEtaleTopology
            (ProEt.topology X)).obj F).obj := by
    rw [← h, Category.assoc, Iso.hom_inv_id_app_assoc]
    exact h₂
  calc (pointSmallEtale t).toPresheafFiber P w F.obj ≫
        (etaleToProEtaleGeometricStalkIso t Λ).hom.app F
      = ((pointSmallEtale t).toPresheafFiber P w F.obj ≫
          ((pointSmallEtale t).uliftSheafFiberIso.{u + 1} (ModuleCat.{u + 1} Λ)).inv.app F ≫
            c.hom.app F) ≫ Φ.sheafFiber.map (e.hom.app F) := by
        simp only [etaleToProEtaleGeometricStalkIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.whiskerRight_app, Category.id_comp, Category.assoc]
        try rfl
    _ = (adj.unit.app F).hom.app (op P) ≫
          Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
            (((Scheme.toProEt X).sheafPullback (ModuleCat.{u + 1} Λ) X.smallEtaleTopology
              (ProEt.topology X)).obj F).obj ≫ Φ.presheafFiber.map (e.hom.app F).hom := by
        rw [hA, Category.assoc]
        try rfl
    _ = (adj.unit.app F).hom.app (op P) ≫ (e.hom.app F).hom.app (op ((Scheme.toProEt X).obj P)) ≫
          Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
            ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj F).obj := by
        rw [h₃]
    _ = (adj.unit.app F ≫ ((Scheme.toProEt X).sheafPushforwardContinuous (ModuleCat.{u + 1} Λ)
            X.smallEtaleTopology (ProEt.topology X)).map (e.hom.app F)).hom.app (op P) ≫ Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
            ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj F).obj := by
        rw [← Category.assoc]
        try rfl
    _ = ((comparisonAdjunction (ModuleCat.{u + 1} Λ) X).unit.app F).hom.app (op P) ≫
          Φ.toPresheafFiber ((Scheme.toProEt X).obj P) (ULift.up w)
            ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj F).obj :=
        congrArg (fun φ ↦ φ.hom.app (op P) ≫ Φ.toPresheafFiber ((Scheme.toProEt X).obj P)
          (ULift.up w) ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj F).obj) h₄

end Langlands.AlgebraicGeometry
