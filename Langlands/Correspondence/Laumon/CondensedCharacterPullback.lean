import Langlands.Correspondence.Laumon.CondensedCharacterCoverAdjoint
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.BaseChange

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ]

private abbrev CoeffModules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

private abbrev CoeffPushforward {X : Scheme.{u}} (Y : Over X) :=
  (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)

attribute [local irreducible] CondensedRing.upperStar CondensedRing.lowerStar CondensedRing.upperStarComp
  CondensedRing.lowerStarComp CondensedRing.upperStarLowerStarAdjunction
attribute [local implicit_reducible] condensedUnit

/-- Pullback of a map into coefficient functions along a square of covers. -/
def condensedRootPullbackMap {X S : Scheme.{u}} (g : X ⟶ S) (P : Over X)
    {Q : Over S} (s : Over.mk (P.hom ≫ g) ⟶ Q)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q) :
    (CondensedRing.upperStar Λ g).obj M ⟶ CoeffPushforward Λ P :=
  ((CondensedRing.upperStarLowerStarAdjunction Λ g).homEquiv M
    (CoeffPushforward Λ P)).symm
      ((i ≫ condensedPull Λ s) ≫
        (CondensedRing.lowerStarComp Λ P.hom g).inv.app (condensedUnit Λ P.left))

private theorem composed_adjoint
    {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {L : C ⥤ E} {R : E ⥤ C}
    (a : F ⊣ G) (b : H ⊣ I) (c : L ⊣ R) (θ : L ≅ F ⋙ H)
    (M : C) (N : E) (v : M ⟶ R.obj N) :
    ((a.comp b).homEquiv M N).symm
      (v ≫ (conjugateIsoEquiv (a.comp b) c θ).inv.app N) =
        θ.inv.app M ≫ (c.homEquiv M N).symm v := by
  let γ := conjugateIsoEquiv (a.comp b) c θ
  have h := homEquiv_comp_conjugateEquiv_app (a.comp b) c θ.hom
    (θ.inv.app M ≫ (c.homEquiv M N).symm v)
  simp only [Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply] at h
  apply ((a.comp b).homEquiv M N).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_mono (γ.hom.app N)).1
  rw [Category.assoc, γ.inv_hom_id_app, Category.comp_id]
  exact h.symm

private theorem pushforward_composite_adjoint {X S T : Scheme.{u}} (g : X ⟶ S) (π : T ⟶ X)
    {M : CoeffModules Λ S} {N : CoeffModules Λ T}
    (v : M ⟶ (CondensedRing.lowerStar Λ (π ≫ g)).obj N) :
    (CondensedRing.upperStar Λ π).map
      (((CondensedRing.upperStarLowerStarAdjunction Λ g).homEquiv M
        ((CondensedRing.lowerStar Λ π).obj N)).symm
          (v ≫ (CondensedRing.lowerStarComp Λ π g).inv.app N)) ≫
        (CondensedRing.upperStarLowerStarAdjunction Λ π).counit.app N =
      (CondensedRing.upperStarComp Λ π g).inv.app M ≫
        (CondensedRing.upperStar Λ (π ≫ g)).map v ≫
          (CondensedRing.upperStarLowerStarAdjunction Λ (π ≫ g)).counit.app N := by
  have h := composed_adjoint (CondensedRing.upperStarLowerStarAdjunction Λ g)
    (CondensedRing.upperStarLowerStarAdjunction Λ π)
    (CondensedRing.upperStarLowerStarAdjunction Λ (π ≫ g))
    (CondensedRing.upperStarComp Λ π g) M N v
  rw [CondensedRing.conjugateIsoEquiv_upperStarComp] at h
  simpa only [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Adjunction.homEquiv_counit,
    Category.assoc] using h

/-- The adjoint of the pulled-back coefficient map is evaluation at the specified root. -/
theorem condensedRootPullbackMap_adjoint {X S : Scheme.{u}} (g : X ⟶ S) (P : Over X)
    {Q : Over S} (s : Over.mk (P.hom ≫ g) ⟶ Q)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q) :
    (CondensedRing.upperStar Λ P.hom).map (condensedRootPullbackMap Λ g P s i) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ P.hom).counit.app (condensedUnit Λ P.left) =
        (CondensedRing.upperStarComp Λ P.hom g).inv.app M ≫
          condensedEvaluation Λ (P.hom ≫ g) s i := by
  unfold condensedRootPullbackMap condensedEvaluation
  exact pushforward_composite_adjoint Λ g P.hom (N := condensedUnit Λ P.left)
    (i ≫ condensedPull Λ s)

private def sectionPullback {X T W : Scheme.{u}} (p : T ⟶ X) (q : W ⟶ X)
    (t : W ⟶ T) (w : t ≫ p = q) :
    (CondensedRing.lowerStar Λ p).obj (condensedUnit Λ T) ⟶
      (CondensedRing.lowerStar Λ q).obj (condensedUnit Λ W) :=
  (CondensedRing.lowerStar Λ p).map
      (((CondensedRing.upperStarLowerStarAdjunction Λ t).homEquiv
        (condensedUnit Λ T) (condensedUnit Λ W)) (regularUnitIso Λ t).inv) ≫
    (CondensedRing.lowerStarComp Λ t p).hom.app (condensedUnit Λ W) ≫
      (CondensedRing.lowerStarCongr Λ w).hom.app (condensedUnit Λ W)

private theorem condensedPull_eq_sectionPullback {X : Scheme.{u}} {P Q : Over X}
    (t : P ⟶ Q) :
    condensedPull Λ t = sectionPullback Λ Q.hom P.hom t.left (Over.w t) := by
  unfold condensedPull sectionPullback
  exact congrArg (fun v ↦ (CondensedRing.lowerStar Λ Q.hom).map v ≫
    (CondensedRing.lowerStarComp Λ t.left Q.hom).hom.app (condensedUnit Λ P.left) ≫
      (CondensedRing.lowerStarCongr Λ (Over.w t)).hom.app (condensedUnit Λ P.left))
    (coefficientUnit_eq_adjoint Λ t.left)

private theorem sectionPullback_push {X S T W : Scheme.{u}} (g : X ⟶ S)
    (p : T ⟶ X) (q : W ⟶ X) (t : W ⟶ T) (w : t ≫ p = q) :
    (CondensedRing.lowerStar Λ g).map (sectionPullback Λ p q t w) ≫
        (CondensedRing.lowerStarComp Λ q g).hom.app (condensedUnit Λ W) =
      (CondensedRing.lowerStarComp Λ p g).hom.app (condensedUnit Λ T) ≫
        sectionPullback Λ (p ≫ g) (q ≫ g) t (by rw [← Category.assoc, w]) := by
  subst q
  unfold sectionPullback
  simp only [CondensedRing.lowerStarCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, Functor.map_comp, Category.assoc]
  have h := congrArg (fun e ↦ e.hom.app (condensedUnit Λ W))
    (CondensedRing.lowerStarComp_assoc Λ t p g)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, CondensedRing.lowerStarCongr] at h
  erw [← h, ← NatTrans.naturality_assoc]
  rfl

/-- Pullback of coefficient functions commutes with the comparison for composite
pushforwards when the cover is regarded over another base. -/
theorem condensedPull_map_over {X S : Scheme.{u}} (g : X ⟶ S) {P Q : Over X} (t : P ⟶ Q) :
    (CondensedRing.lowerStar Λ g).map (condensedPull Λ t) ≫
        (CondensedRing.lowerStarComp Λ P.hom g).hom.app (condensedUnit Λ P.left) =
      (CondensedRing.lowerStarComp Λ Q.hom g).hom.app (condensedUnit Λ Q.left) ≫
        condensedPull Λ ((Over.map g).map t) := by
  rw [condensedPull_eq_sectionPullback Λ t,
    condensedPull_eq_sectionPullback Λ ((Over.map g).map t)]
  exact sectionPullback_push Λ g Q.hom P.hom t.left (Over.w t)

attribute [local instance] coefficientLinear

private theorem conjugate_inv {C : Type*} [Category C] {A B : C}
    (e : A ≅ B) (a : A ⟶ A) (b : B ⟶ B) (w : a ≫ e.hom = e.hom ≫ b) :
    e.inv ≫ a = b ≫ e.inv := by
  apply (cancel_mono e.hom).1
  rw [Category.assoc, w, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem adjunct_comp_eq_smul {C D R : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Ring R] [Linear R C] [Linear R D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Linear R] (adj : F ⊣ G)
    {M : C} {N : D} (v : M ⟶ G.obj N) (d : N ⟶ N) (r : R)
    (h : v ≫ G.map d = r • v) :
    (adj.homEquiv M N).symm v ≫ d = r • (adj.homEquiv M N).symm v := by
  have hn := adj.counit.naturality d
  simp only [Functor.comp_map, Functor.id_map] at hn
  simp only [Adjunction.homEquiv_counit]
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, h, Functor.map_smul, Linear.smul_comp]

private theorem evaluation_pull_eigen {S : Scheme.{u}} {P Q : Over S}
    (s : P ⟶ Q) (a : P ⟶ P) (b : Q ⟶ Q) (w : a ≫ s = s ≫ b)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q)
    (r : MonObj.Γ Λ) (hi : i ≫ condensedPull Λ b = r • i) :
    (i ≫ condensedPull Λ s) ≫ condensedPull Λ a = r • (i ≫ condensedPull Λ s) := by
  calc
    _ = i ≫ condensedPull Λ (a ≫ s) := by rw [condensedPull_comp, Category.assoc]
    _ = i ≫ condensedPull Λ (s ≫ b) := congrArg (fun t ↦ i ≫ condensedPull Λ t) w
    _ = (i ≫ condensedPull Λ b) ≫ condensedPull Λ s := by
      rw [condensedPull_comp, Category.assoc]
    _ = _ := by rw [hi, Linear.smul_comp]

private theorem condensedRootPullbackMap_eigen {X S : Scheme.{u}} (g : X ⟶ S) (P : Over X)
    {Q : Over S} (s : Over.mk (P.hom ≫ g) ⟶ Q) (a : P ⟶ P) (b : Q ⟶ Q)
    (w : (Over.map g).map a ≫ s = s ≫ b)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q)
    (r : MonObj.Γ Λ) (hi : i ≫ condensedPull Λ b = r • i) :
    condensedRootPullbackMap Λ g P s i ≫ condensedPull Λ a =
      r • condensedRootPullbackMap Λ g P s i := by
  let := ProEtale.condensedModulePullback_linear Λ g
  let c := (CondensedRing.lowerStarComp Λ P.hom g).app (condensedUnit Λ P.left)
  let d := condensedPull Λ a
  let e := condensedPull Λ ((Over.map g).map a)
  let G := CondensedRing.lowerStar Λ g
  let v := i ≫ condensedPull Λ s
  have hc : c.inv ≫ G.map d = e ≫ c.inv :=
    conjugate_inv c _ _ (condensedPull_map_over Λ g a)
  have he : v ≫ e = r • v := evaluation_pull_eigen Λ s _ b w i r hi
  unfold condensedRootPullbackMap
  apply adjunct_comp_eq_smul
  change (v ≫ c.inv) ≫ G.map d = r • (v ≫ c.inv)
  rw [Category.assoc, hc, ← Category.assoc, he, Linear.smul_comp]

private theorem isIso_condensedRootPullbackMap_adjoint {X S : Scheme.{u}}
    (g : X ⟶ S) (P : Over X) {Q : Over S} (s : Over.mk (P.hom ≫ g) ⟶ Q)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q)
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left))) :
    IsIso ((CondensedRing.upperStar Λ P.hom).map (condensedRootPullbackMap Λ g P s i) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ P.hom).counit.app (condensedUnit Λ P.left)) := by
  let := hi
  let := isIso_condensedEvaluation_of_adjoint Λ (P.hom ≫ g) s i
  rw [condensedRootPullbackMap_adjoint Λ g P s i]
  infer_instance

/-- An equivariant root map identifies the character of the pulled-back coefficient map. -/
theorem condensedRootPullbackMap_eigenmap {X S : Scheme.{u}} (g : X ⟶ S) (P : Over X)
    {Q : Over S} (s : Over.mk (P.hom ≫ g) ⟶ Q)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut P)
    (χ : AddChar G (MonObj.Γ Λ)) (τ : G → (Q ⟶ Q))
    (w : ∀ a, (Over.map g).map (σ (Multiplicative.ofAdd a)).asIso.hom ≫ s = s ≫ τ a)
    {M : CoeffModules Λ S} (i : M ⟶ CoeffPushforward Λ Q)
    (eigen : ∀ a, i ≫ condensedPull Λ (τ a) = χ a • i)
    (hi : IsIso ((CondensedRing.upperStar Λ Q.hom).map i ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Q.hom).counit.app (condensedUnit Λ Q.left))) :
    CondensedEigenmap Λ P G σ χ (condensedRootPullbackMap Λ g P s i) :=
  condensedEigenmap_of_smul Λ P G σ χ _
    (fun a ↦ condensedRootPullbackMap_eigen Λ g P s _ _ (w a) i (χ a) (eigen a))
    (isIso_condensedRootPullbackMap_adjoint Λ g P s i hi)

end AlgebraicGeometry.ArtinSchreierTrace
