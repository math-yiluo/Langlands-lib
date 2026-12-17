/-
The constant sheaf calculations adapt ContinuousCoefficientPullbackIso,
ProEtaleConstantSectionMapComposition and ProEtaleConstantMapComposition from
weil-conjectures at a25955cde4f85f67bef3149a6efc3efe20c22132.
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in licenses/WeilConjectures/LICENSE.
Modified in the Library on 17 December 2026 to treat constant abelian sheaves.
-/
import Langlands.Geometry.ChernSource
import WeilConjectures.WeilSheaf.SmoothPurityFreePullbackComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence
import WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheaf

/-! # Pullback coherence of the source of the Chern class -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry.ChernSource

open Perverse RationalChern ProEtaleChern

section Constant
open Scheme Opposite
attribute [local instance 100001] WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Ab.{u+1})

private abbrev cst (S : Scheme.{u}) (B : Ab.{u+1}) :=
  (constantSheaf (ProEt.topology S) Ab.{u+1}).obj B

private abbrev sectionMap (S : Scheme.{u}) (B : Ab.{u+1}) :=
  toSheafify (ProEt.topology S) ((Functor.const S.ProEtᵒᵖ).obj B)

private abbrev direct := proEtaleConstantDirectImageMap f Ab.{u+1} A

private abbrev inverseMap :=
  ((upperStarLowerStarAdjunction Ab.{u+1} f).homEquiv (cst Y A) (cst X A)).symm (direct f A)

/-- Identify the map on constant abelian sheaves by uniqueness of the left
adjoint of taking sections over the inverse image of the terminal object. -/
private lemma inverseMap_isIso : IsIso (inverseMap f A) := by
  let T := ⊤_ Y.ProEt
  let hT := terminalIsTerminal (C := Y.ProEt)
  let hGT := hT.isTerminalObj (proEtaleBaseChange f)
  let adjY := constantSheafAdj (ProEt.topology Y) Ab.{u+1} hT
  let adjX := constantSheafAdj (ProEt.topology X) Ab.{u+1} hGT
  let adjf := upperStarLowerStarAdjunction Ab.{u+1} f
  let adj := (adjY.comp adjf).ofNatIsoRight
    ((proEtaleBaseChange f).sheafPushforwardContinuousCompSheafSectionsObjIso
      Ab.{u+1} (ProEt.topology Y) (ProEt.topology X) (op T))
  have he : inverseMap f A = (adj.leftAdjointUniq adjX).hom.app A := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    erw [Adjunction.homEquiv_ofNatIsoRight_apply]
    change (adjY.comp adjf).homEquiv _ _ (inverseMap f A) ≫ 𝟙 _ = _
    rw [Category.comp_id, Adjunction.comp_homEquiv]
    change adjY.homEquiv _ _ (adjf.homEquiv _ _ ((adjf.homEquiv _ _).symm (direct f A))) = _
    rw [Equiv.apply_symm_apply]
    change ((constantPresheafAdj Ab.{u+1} hT).comp
      (sheafificationAdjunction (ProEt.topology Y) Ab.{u+1})).homEquiv _ _ (direct f A) = _
    rw [Adjunction.comp_homEquiv]
    change (constantPresheafAdj Ab.{u+1} hT).homEquiv _ _
      ((sheafificationAdjunction (ProEt.topology Y) Ab.{u+1}).homEquiv _ _
        (((sheafificationAdjunction (ProEt.topology Y) Ab.{u+1}).homEquiv _ _).symm _)) = _
    erw [Equiv.apply_symm_apply]
    change 𝟙 A ≫ _ = _
    rw [Category.id_comp]
    rfl
  rw [he]
  infer_instance

private lemma direct_section (U : Y.ProEtᵒᵖ) :
    (sectionMap Y A).app U ≫ (direct f A).hom.app U =
      (sectionMap X A).app ((proEtaleBaseChange f).op.obj U) := by
  have h := Equiv.apply_symm_apply
    ((sheafificationAdjunction (ProEt.topology Y) Ab.{u+1}).homEquiv
      ((Functor.const Y.ProEtᵒᵖ).obj A) ((lowerStar Ab.{u+1} f).obj (cst X A)))
    (Functor.whiskerLeft (proEtaleBaseChange f).op (sectionMap X A))
  exact congrArg (fun t ↦ t.app U) h

private lemma section_naturality {U V : X.ProEtᵒᵖ} (a : U ⟶ V) :
    (sectionMap X A).app V = (sectionMap X A).app U ≫ (cst X A).obj.map a := by
  have h := (sectionMap X A).naturality a
  change 𝟙 A ≫ _ = _ at h
  rw [Category.id_comp] at h
  exact h

private lemma direct_comp : direct (f ≫ g) A = direct g A ≫
    (lowerStar Ab.{u+1} g).map (direct f A) ≫ (lowerStarComp Ab.{u+1} f g).hom.app (cst X A) := by
  apply ((sheafificationAdjunction (ProEt.topology Z) Ab.{u+1}).homEquiv
    ((Functor.const Z.ProEtᵒᵖ).obj A) _).injective
  apply NatTrans.ext
  funext U
  let V := (proEtaleBaseChange g).op.obj U
  change (sectionMap Z A).app U ≫ (direct (f ≫ g) A).hom.app U =
    (sectionMap Z A).app U ≫ (direct g A).hom.app U ≫ (direct f A).hom.app V ≫
      ((lowerStarComp Ab.{u+1} f g).hom.app (cst X A)).hom.app U
  erw [direct_section, ← Category.assoc, direct_section, ← Category.assoc, direct_section,
    lowerStarComp_hom_app_hom_app]
  exact section_naturality A _

private lemma inverseMap_comp :
    inverseMap (f ≫ g) A = (upperStarComp Ab.{u+1} f g).hom.app (cst Z A) ≫
      (upperStar Ab.{u+1} f).map (inverseMap g A) ≫ inverseMap f A := by
  let adjg := upperStarLowerStarAdjunction Ab.{u+1} g
  let adjf := upperStarLowerStarAdjunction Ab.{u+1} f
  let adj := upperStarLowerStarAdjunction Ab.{u+1} (f ≫ g)
  have hκ := unit_conjugateEquiv (adjg.comp adjf) adj
    (upperStarComp Ab.{u+1} f g).hom (cst Z A)
  rw [conjugateEquiv_upperStarComp_hom Ab.{u+1} f g] at hκ
  change (adj.homEquiv (cst Z A) (cst X A)).symm (direct (f ≫ g) A) = _
  rw [direct_comp]
  apply (adj.homEquiv (cst Z A) (cst X A)).injective
  rw [Equiv.apply_symm_apply, adj.homEquiv_naturality_right]
  change _ = (adj.unit.app (cst Z A) ≫ (lowerStar Ab.{u+1} (f ≫ g)).map _) ≫
    (lowerStar Ab.{u+1} (f ≫ g)).map _
  rw [← hκ, Category.assoc, ← (lowerStarComp Ab.{u+1} f g).hom.naturality]
  conv_rhs => rw [← Category.assoc]
  change _ = ((adjg.comp adjf).homEquiv (cst Z A) (cst X A))
    ((upperStar Ab.{u+1} f).map (inverseMap g A) ≫ inverseMap f A) ≫ _
  rw [Adjunction.comp_homEquiv]
  change _ = (adjg.homEquiv _ _) ((adjf.homEquiv _ _) _) ≫ _
  dsimp only [inverseMap]
  erw [adjf.homEquiv_naturality_left, Equiv.apply_symm_apply,
    adjg.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp only [Category.assoc]

/-- The chosen comparison on constant integers is invertible. -/
lemma pullInt_isIso : IsIso (pullInt f) :=
  inverseMap_isIso f (AddCommGrpCat.of (ULift.{u+1} ℤ))

/-- Successive comparisons on integers agree with comparison along the composite. -/
lemma pullInt_comp : pullInt (f ≫ g) = (upperStarComp Ab.{u+1} f g).hom.app (integers Z) ≫
    (upperStar Ab.{u+1} f).map (pullInt g) ≫ pullInt f :=
  inverseMap_comp f g (AddCommGrpCat.of (ULift.{u+1} ℤ))

end Constant

attribute [local instance 100001] CondensedRing.monoidal_upperStar

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

-- Express the comparison using the same free functor as its composition law.
private abbrev comparison :=
  (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) f).hom.app
    (integers Y) ≫ (Mod.freeFunctor (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)).map
      (pullInt f)

/-- Pullback preserves the free module on the constant integer sheaf. -/
lemma pullSource_isIso : IsIso (pullSource ℓ f) := by
  let := pullInt_isIso f
  change IsIso (comparison ℓ f)
  unfold comparison
  infer_instance

/-- The generator transported from the terminal scheme identifies the two sources. -/
lemma generator_isIso (S : Scheme.{u}) : IsIso (generator ℓ S) := by
  let := pullSource_isIso ℓ (terminal.from S)
  unfold generator fromBase
  infer_instance

private lemma comparison_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : E ⥤ D) {U V W : C} {I J K L : E} {Q : D}
    {a : U ⟶ V} {b : V ⟶ W} {c : F.obj W ⟶ G.obj K} {d : F.obj V ⟶ G.obj J}
    {e : Q ⟶ G.obj I} {k : Q ⟶ F.obj U} {l : I ⟶ J} {m : J ⟶ K} {n : K ⟶ L}
    {p : I ⟶ L} (hp : p = l ≫ m ≫ n)
    (hn : F.map b ≫ c = d ≫ G.map m)
    (hc : k ≫ F.map a ≫ d = e ≫ G.map l) :
    e ≫ G.map p = k ≫ F.map (a ≫ b) ≫ c ≫ G.map n := by
  rw [hp, G.map_comp, G.map_comp, F.map_comp, Category.assoc,
    reassoc_of% hn, reassoc_of% hc]

/-- The free module comparison inherits the composition law on integers. -/
lemma pullSource_comp :
    pullSource ℓ (f ≫ g) =
      (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) f g).hom.app (source ℓ Z) ≫
        (pull ℓ f).map (pullSource ℓ g) ≫ pullSource ℓ f := by
  have hn := (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) f).hom.naturality
    (pullInt g)
  dsimp only [Functor.comp_map] at hn
  have hc := CondensedRing.purity_freeFunctorCompUpperStarIso_comp
    (Profinite.padicAlgClRingObj ℓ) f g (integers Z)
  exact comparison_comp (pull ℓ f)
    (Mod.freeFunctor (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))
    (pullInt_comp f g) hn hc

private lemma transport {A B C : Type*} [Category A] [Category B] [Category C]
    (F : B ⥤ A) (G : C ⥤ B) (H : C ⥤ A) (e : H ≅ G ⋙ F)
    {I U : A} {J V : B} {K W : C}
    (i : F.obj J ≅ I) (j : G.obj K ≅ J) (k : H.obj K ≅ I)
    (u : F.obj V ⟶ U) (v : G.obj W ⟶ V) (w : H.obj W ⟶ U)
    (hi : e.hom.app K ≫ F.map j.hom ≫ i.hom = k.hom)
    (hu : w = e.hom.app W ≫ F.map v ≫ u) (m : K ⟶ W) :
    F.map (j.inv ≫ G.map m ≫ v) ≫ u = i.hom ≫ k.inv ≫ H.map m ≫ w := by
  have hn := e.hom.naturality m
  dsimp only [Functor.comp_map] at hn
  rw [hu, reassoc_of% hn, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have ht : F.map j.inv = i.hom ≫ k.inv ≫ e.hom.app K := by
    apply (cancel_mono (F.map j.hom ≫ i.hom)).mp
    rw [← Category.assoc, ← Functor.map_comp, j.inv_hom_id, F.map_id,
      Category.id_comp, Category.assoc, Category.assoc, hi, k.inv_hom_id, Category.comp_id]
  rw [ht, Category.assoc, Category.assoc]

/-- Transport from a common base commutes with further pullback. -/
lemma fromBase_naturality :
    (pull ℓ f).map (fromBase ℓ g) ≫ pullSource ℓ f =
      (pullUnit ℓ f).hom ≫ fromBase ℓ (f ≫ g) :=
  transport (pull ℓ f) (pull ℓ g) (pull ℓ (f ≫ g))
    (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) f g)
    (pullUnit ℓ f) (pullUnit ℓ g) (pullUnit ℓ (f ≫ g))
    (pullSource ℓ f) (pullSource ℓ g) (pullSource ℓ (f ≫ g))
    (CondensedRing.upperStarComp_hom_app_unit (Profinite.padicAlgClRingObj ℓ) f g)
    (pullSource_comp ℓ f g) (basic ℓ Z).inv

/-- The chosen generators commute with pullback along every scheme morphism. -/
lemma naturality : (pull ℓ f).map (generator ℓ Y) ≫ pullSource ℓ f =
    (pullUnit ℓ f).hom ≫ generator ℓ X := by
  unfold generator
  rw [fromBase_naturality, terminal.comp_from]

end Langlands.Geometry.ChernSource

namespace Langlands.Geometry

/-- The tensor unit identifies functorially with the source of the rational Chern class. -/
theorem chernSource : ChernSourceStatement.{u} := by
  intro ℓ _
  exact ⟨ChernSource.generator_isIso ℓ, fun _ _ f ↦ ChernSource.naturality ℓ f⟩

end Langlands.Geometry
