import Langlands.Geometry.EtaleCohomologyExt
import Langlands.Geometry.EtaleConstantUnitPullback
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftExt
import WeilConjectures.SixFunctors.Etale.ConstantCohomologyExt
import WeilConjectures.AlgebraicGeometry.ProEtale.EtaleCohomologyComparison
import WeilConjectures.AlgebraicGeometry.ProEtale.ContinuousSheafPullback
import WeilConjectures.SixFunctors.ProEtale.Adic.FiniteAdicFrobenius
import WeilConjectures.SixFunctors.ProEtale.Comparison.CohomologyLimit
import WeilConjectures.SixFunctors.ProEtale.Adic.ConstantIntLowerStar
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.CoherenceLegacy
import WeilConjectures.CategoryTheory.Sites.ModuleCohomologyExt

/-! # From `Ext` over `R` on the small étale site to pro-étale cohomology

An `Ext` class out of `R_Y` of an étale sheaf of `R`-modules gives a pro-étale cohomology class of
its image under the exact functor `P = ν^* ∘ forget ∘ lift` (`extToProEtaleH`). This map is
bijective for quasi-compact quasi-separated schemes (`bijective_extToProEtaleH`) and compatible with
pullback along isomorphisms of schemes (`extToProEtaleH_pullback`). -/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Geometry.EtaleProEtaleCohomologyComparison

set_option autoImplicit false


section Generic

variable {C : Type w} {D : Type w'} {E : Type w''} [Category.{v} C] [Category.{v'} D]
  [Category.{v''} E] [Abelian C] [Abelian D] [Abelian E]
  [HasExt.{v} C] [HasExt.{v'} D] [HasExt.{v''} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- `e ↦ u ∘ F(e)` followed by `e' ↦ v ∘ G(e')` is `e ↦ (v ≫ G(u)) ∘ (F ⋙ G)(e)`. -/
lemma mapExtComp_mapExtComp [EnoughInjectives C] {X : C} {X' : D} {X'' : E}
    (u : X' ⟶ F.obj X) (w : X'' ⟶ G.obj X') (Y : C) (n : ℕ) (e : Abelian.Ext X Y n) :
    G.mapExtComp w (F.obj Y) n (F.mapExtComp u Y n e) =
      (F ⋙ G).mapExtComp (w ≫ G.map u) Y n e := by
  rw [Functor.mapExtComp_apply, Functor.mapExtComp_apply, Functor.mapExtComp_apply,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_mapExactFunctor, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]

/-- A natural transformation between exact functors intertwines the maps `e ↦ w ∘ G(e)`. -/
lemma mapExtComp_comp_mk₀_app {G₁ G₂ : C ⥤ D} [G₁.Additive] [PreservesFiniteLimits G₁]
    [PreservesFiniteColimits G₁] [G₂.Additive] [PreservesFiniteLimits G₂]
    [PreservesFiniteColimits G₂] (τ : G₁ ⟶ G₂) {X : C} {X' : D} (w : X' ⟶ G₁.obj X) (Y : C)
    (n : ℕ) (x : Abelian.Ext X Y n) :
    (G₁.mapExtComp w Y n x).comp (Abelian.Ext.mk₀ (τ.app Y)) (add_zero n) =
      G₂.mapExtComp (w ≫ τ.app X) Y n x := by
  rw [Functor.mapExtComp_apply, Functor.mapExtComp_apply, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]

end Generic

section ProEtaleUnit

open Opposite _root_.AlgebraicGeometry AlgebraicGeometry.Etale EtaleConstantUnitPullback

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- `ν_* ∘ g_*` and `g_* ∘ ν_*` agree on morphisms: both restrict sections along base change. -/
lemma comparisonLowerStar_map_lowerStar
    {F G : Sheaf (Scheme.ProEt.topology Z) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) :
    (ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} Y).map
        ((ProEtale.lowerStar AddCommGrpCat.{u + 1} g).map φ) =
      (Etale.lowerStar AddCommGrpCat.{u + 1} g).map
        ((ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} Z).map φ) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
variable (S : Scheme.{u}) in
/-- The map `ℤ_S ⟶ ν_* ℤ_S` (unit of `ν^* ⊣ ν_*` followed by `ν^* ℤ ≅ ℤ`) has the section `1` of
the pro-étale `ℤ_S` as global section. -/
lemma constantHomEquiv_comparisonAdjunction_unit :
    Sheaf.constantHomEquiv (Scheme.Etale.isTerminalMkId S) _
      ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} S).unit.app
          ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} S).map
          (ProEtale.constantIntIsoComparisonUpperStar S).inv) =
      Sheaf.constantHomEquiv (Scheme.ProEt.isTerminalMkId S) _ (𝟙 _) := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    (((constantSheafAdj S.smallEtaleTopology AddCommGrpCat.{u + 1}
          (Scheme.Etale.isTerminalMkId S)).comp
        (ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} S)).ofNatIsoRight
      (S.toProEt.sheafPushforwardContinuousCompSheafSectionsObjIso AddCommGrpCat.{u + 1}
        S.smallEtaleTopology (Scheme.ProEt.topology S) (op (Scheme.Etale.mk (𝟙 S)))))
    (constantSheafAdj (Scheme.ProEt.topology S) AddCommGrpCat.{u + 1}
      (Scheme.ProEt.isTerminalMkId S))
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  rw [ofNatIsoRight_unit_app, Adjunction.comp_unit_app] at h1
  simp only [Sheaf.constantHomEquiv, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
    Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  rw [← h1]
  rfl

omit g in
/-- Restrictions of a section of `ℤ_Y` over the terminal object along any two maps agree. -/
lemma constantIntSheaf_map_eq {W : Y.ProEt} (ρ₁ ρ₂ : W ⟶ Scheme.ProEt.mk (𝟙 Y))
    (x : (ProEtale.constantIntSheaf Y).obj.obj (op (Scheme.ProEt.mk (𝟙 Y)))) :
    (ProEtale.constantIntSheaf Y).obj.map ρ₁.op x = (ProEtale.constantIntSheaf Y).obj.map ρ₂.op x := by
  rw [(Scheme.ProEt.isTerminalMkId Y).hom_ext ρ₁ ρ₂]

omit g in
/-- Restricting along an isomorphism and back is the identity. -/
lemma map_hom_map_inv_apply {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    {X X' : C} (e : X ≅ X') (x : F.obj (op X)) :
    F.map e.hom.op (F.map e.inv.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, e.hom_inv_id, op_id, F.map_id,
    ConcreteCategory.id_apply]

/-- `ν^* g^* ≅ g^* ν^*` is the conjugate of the identification `ν_* g_* = g_* ν_*`. -/
lemma comparisonUpperStarUpperStarIso_hom :
    (ProEtale.comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} g).hom =
      (conjugateEquiv
        ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).comp
          (ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Z))
        ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Y).comp
          (ProEtale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g))).symm
        (ProEtale.lowerStarComparisonLowerStarIso AddCommGrpCat.{u + 1} g).inv :=
  rfl

/-- The inverse of `ℤ_Z ≅ g^* ℤ_Y`, unfolded through `ν^*`. -/
lemma upperStarConstantIntIso_inv_comp_eq :
    (ProEtale.upperStar AddCommGrpCat.{u + 1} g).map
        (ProEtale.constantIntIsoComparisonUpperStar Y).inv ≫
      (ProEtale.upperStarConstantIntIso g).inv =
    (ProEtale.comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} g).hom.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.comparisonUpperStar AddCommGrpCat.{u + 1} Z).map
        (constantIntUpperStarIso g).inv ≫
      (ProEtale.constantIntIsoComparisonUpperStar Z).inv := by
  have hinv : (ProEtale.upperStarConstantIntIso g).inv =
      (ProEtale.upperStar AddCommGrpCat.{u + 1} g).map
        (ProEtale.constantIntIsoComparisonUpperStar Y).hom ≫
      (ProEtale.comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} g).hom.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.comparisonUpperStar AddCommGrpCat.{u + 1} Z).map
        (constantIntUpperStarIso g).inv ≫
      (ProEtale.constantIntIsoComparisonUpperStar Z).inv :=
    rfl
  rw [hinv, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The étale shadow of the unit of `g^* ⊣ g_*` at `ℤ`: both maps `ℤ_Y ⟶ g_* ν_* ℤ_Z` have the
section `1` of `ℤ_Z`, restricted to `Z`, as global section. -/
lemma etale_unit_key :
    (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (Etale.lowerStar AddCommGrpCat.{u + 1} g).map ((constantIntUpperStarIso g).inv ≫
        (ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Z).unit.app
          ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} Z).map
          (ProEtale.constantIntIsoComparisonUpperStar Z).inv) =
    (ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Y).unit.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} Y).map
        ((ProEtale.constantIntIsoComparisonUpperStar Y).inv ≫
          ProEtale.constantIntSheafToLowerStar g) := by
  let h1 : IsTerminal (g.Etale.obj (⊤_ Y.Etale)) :=
    terminalIsTerminal.ofIso (PreservesTerminal.iso g.Etale).symm
  let h2 : IsTerminal (g.Etale.obj (Scheme.Etale.mk (𝟙 Y))) :=
    (Scheme.Etale.isTerminalMkId Y).isTerminalObj g.Etale
  have hv : Sheaf.constantHomEquiv (Scheme.Etale.isTerminalMkId Y) _
      ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app
          ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} g).map (constantIntUpperStarIso g).inv) =
      Sheaf.constantHomEquiv h2 _ (𝟙 _) := by
    rw [constantHomEquiv_eq_map _ (Scheme.Etale.isTerminalMkId Y) terminalIsTerminal
        (terminal.from _),
      ← constantHomEquiv_id_map _ h2 h1 (g.Etale.map (terminal.from _)),
      ← constantHomEquiv_id_map _ h1 terminalIsTerminal (PreservesTerminal.iso g.Etale).hom,
      ← constantHomEquiv_unit_constantIntUpperStarIso g, map_hom_map_inv_apply]
    rfl
  have hσ := ProEtale.constantIntSheafHomAddEquiv_comp (𝟙 (ProEtale.constantIntSheaf Y))
    (ProEtale.constantIntSheafToLowerStar g)
  rw [Category.id_comp, ProEtale.constantIntSheafToLowerStar, AddEquiv.apply_symm_apply] at hσ
  apply (Sheaf.constantHomEquiv (Scheme.Etale.isTerminalMkId Y) _).injective
  conv_lhs => rw [Functor.map_comp, ← Category.assoc, Sheaf.constantHomEquiv_comp, hv]
  conv_rhs => rw [Functor.map_comp, ← Category.assoc, Sheaf.constantHomEquiv_comp,
    constantHomEquiv_comparisonAdjunction_unit]
  refine (Sheaf.constantHomEquiv_comp h2 (𝟙 ((constantSheaf Z.smallEtaleTopology
    AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Z).unit.app
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.comparisonLowerStar AddCommGrpCat.{u + 1} Z).map
        (ProEtale.constantIntIsoComparisonUpperStar Z).inv)).symm.trans ?_
  rw [Category.id_comp, constantHomEquiv_eq_map _ h2 (Scheme.Etale.isTerminalMkId Z)
      ((Scheme.Etale.isTerminalMkId Z).from _), constantHomEquiv_comparisonAdjunction_unit]
  refine Eq.trans ?_ hσ
  exact constantIntSheaf_map_eq _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The transpose of `g^* ℤ_Y ≅ ℤ_Z` under `g^* ⊣ g_*` is the map `ℤ_Y ⟶ g_* ℤ_Z` restricting the
section `1`. -/
theorem unit_app_upperStarConstantIntIso_inv :
    (ProEtale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app
        ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.lowerStar AddCommGrpCat.{u + 1} g).map (ProEtale.upperStarConstantIntIso g).inv =
    ProEtale.constantIntSheafToLowerStar g := by
  rw [← cancel_epi (ProEtale.constantIntIsoComparisonUpperStar Y).inv,
    ← Adjunction.unit_naturality_assoc,
    ← Functor.map_comp (ProEtale.lowerStar AddCommGrpCat.{u + 1} g),
    upperStarConstantIntIso_inv_comp_eq]
  apply ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Y).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  rw [← etale_unit_key]
  have hconj := unit_conjugateEquiv_symm
    ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).comp
      (ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Z))
    ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Y).comp
      (ProEtale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g))
    (ProEtale.lowerStarComparisonLowerStarIso AddCommGrpCat.{u + 1} g).inv
    ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
  rw [← comparisonUpperStarUpperStarIso_hom] at hconj
  simp only [Adjunction.comp_unit_app, ProEtale.lowerStarComparisonLowerStarIso, Iso.refl_inv,
    NatTrans.id_app, Functor.comp_map, Category.assoc] at hconj
  erw [Category.comp_id] at hconj
  have key := congrArg (Etale.lowerStar AddCommGrpCat.{u + 1} g).map
    ((ProEtale.comparisonAdjunction AddCommGrpCat.{u + 1} Z).unit_naturality
      (constantIntUpperStarIso g).inv)
  simp only [Functor.map_comp] at key
  simp only [Functor.map_comp]
  rw [← reassoc_of% hconj, comparisonLowerStar_map_lowerStar, comparisonLowerStar_map_lowerStar,
    reassoc_of% key]

set_option backward.isDefEq.respectTransparency false in
/-- For an isomorphism `e`, the maps `ℤ_Y ⟶ e_* ℤ_Z` and `ℤ_Z ⟶ (e⁻¹)_* ℤ_Y` compose to the unit
`ℤ_Y ⟶ e_* (e⁻¹)_* ℤ_Y`. -/
lemma constantIntSheafToLowerStar_comp_lowerStar_map (e : Z ≅ Y) :
    ProEtale.constantIntSheafToLowerStar e.hom ≫
        (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.hom).map
          (ProEtale.constantIntSheafToLowerStar e.inv) =
      (ProEtale.lowerStarUnit AddCommGrpCat.{u + 1} e.inv_hom_id).app
        ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
  apply (ProEtale.constantIntSheafHomAddEquiv _).injective
  rw [ProEtale.constantIntSheafHomAddEquiv_constantIntSheafToLowerStar_comp,
    ← Category.id_comp ((ProEtale.lowerStarUnit AddCommGrpCat.{u + 1} e.inv_hom_id).app _),
    ProEtale.constantIntSheafHomAddEquiv_comp, ProEtale.constantIntSheafToLowerStar,
    AddEquiv.apply_symm_apply]
  simp only [ProEtale.lowerStarUnit, Iso.trans_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ProEtale.lowerStarFactor_inv_app_hom_app,
    ProEtale.lowerStarId_inv_app_hom_app, ProEtale.lowerStar_obj_obj_map',
    ConcreteCategory.comp_apply]
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  rw [← Functor.map_comp, ← op_comp]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
  rw [← Functor.map_comp, ← op_comp]
  exact constantIntSheaf_map_eq _ _ _

/-- For an isomorphism `e`, the inverse of `ℤ_Z ≅ e^* ℤ_Y` is `e^* ≅ (e⁻¹)_*` followed by
`(e⁻¹)_* ℤ_Y ≅ ℤ_Z`. -/
lemma upperStarConstantIntIso_inv_eq (e : Z ≅ Y) :
    (ProEtale.upperStarConstantIntIso e.hom).inv =
      (ProEtale.upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).hom.app
          ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ (ProEtale.constantIntIsoLowerStar e).inv := by
  apply ((ProEtale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} e.hom).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [unit_app_upperStarConstantIntIso_inv,
    reassoc_of% (ProEtale.upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv
      AddCommGrpCat.{u + 1} e ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))),
    ← constantIntSheafToLowerStar_comp_lowerStar_map, Category.assoc, ← Functor.map_comp,
    ProEtale.constantIntSheafToLowerStar_eq_constantIntIsoLowerStar_hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- For an isomorphism `e`, `ℤ_Z ≅ (e⁻¹)_* ℤ_Y ≅ e^* ℤ_Y` is `upperStarConstantIntIso`. -/
theorem constantIntIsoLowerStar_hom_comp_upperStarIsoLowerStarInv_inv (e : Z ≅ Y) :
    (ProEtale.constantIntIsoLowerStar e).hom ≫
        (ProEtale.upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).inv.app
          ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) =
      (ProEtale.upperStarConstantIntIso e.hom).hom := by
  rw [← cancel_mono (ProEtale.upperStarConstantIntIso e.hom).inv, Iso.hom_inv_id,
    upperStarConstantIntIso_inv_eq, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id]

/-- `upperStarConstantIntIso` unfolded through `ν^*`. -/
lemma upperStarConstantIntIso_hom_eq (e : Z ≅ Y) :
    (ProEtale.upperStarConstantIntIso e.hom).hom =
    (ProEtale.constantIntIsoComparisonUpperStar Z).hom ≫
      (ProEtale.comparisonUpperStar AddCommGrpCat.{u + 1} Z).map
        (constantIntUpperStarIso e.hom).hom ≫
      (ProEtale.comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} e.hom).inv.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (ProEtale.upperStar AddCommGrpCat.{u + 1} e.hom).map
        (ProEtale.constantIntIsoComparisonUpperStar Y).inv :=
  rfl

/-- **`ℤ ≅ ν^* ℤ` commutes with pullback along an isomorphism** `e : Z ≅ Y`, the pro-étale
pullback being the pushforward along `e⁻¹`. -/
theorem unit_comparisonUpperStar_pullback (e : Z ≅ Y) :
    (ProEtale.constantIntIsoLowerStar e).hom ≫
        (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map
          (ProEtale.constantIntIsoComparisonUpperStar Y).hom ≫
        (ProEtale.upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).inv.app
          ((ProEtale.comparisonUpperStar AddCommGrpCat.{u + 1} Y).obj
            ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
              (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) ≫
        (ProEtale.comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} e.hom).hom.app
          ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) =
      (ProEtale.constantIntIsoComparisonUpperStar Z).hom ≫
        (ProEtale.comparisonUpperStar AddCommGrpCat.{u + 1} Z).map
          (constantIntUpperStarIso e.hom).hom := by
  have n := (ProEtale.upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).inv.naturality
    (ProEtale.constantIntIsoComparisonUpperStar Y).hom
  rw [reassoc_of% n, reassoc_of% (constantIntIsoLowerStar_hom_comp_upperStarIsoLowerStarInv_inv e),
    upperStarConstantIntIso_hom_eq]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
    Category.comp_id]

end ProEtaleUnit

section Comparison

open _root_.AlgebraicGeometry AlgebraicGeometry.ProEtale
open EtaleInverseImage EtaleDerivedSections EtaleCoefficientUniverseLift
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf sheafLiftUnitSheafIso)
open EtaleConstantUnitPullback

variable (R : Type u) [CommRing R] (Y : Scheme.{u})

/-- `HasExt` for the Library's étale sheaves of `R`-modules, as a lemma for a local instance. -/
lemma hasExt_moduleSheaf : HasExt.{u + 1} (ModuleSheaf Y R) :=
  hasExt_of_enoughInjectives.{u + 1} (ModuleSheaf Y R)

/-- `HasExt` for lifted étale sheaves of `ULift R`-modules, as a lemma for a local instance. -/
lemma hasExt_sheafEtaleLift :
    HasExt.{u + 1} (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))) :=
  inferInstance

/-- `HasExt` for abelian étale sheaves, as a lemma for a local instance. -/
lemma hasExt_sheafEtaleAb : HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  inferInstance

/-- `HasExt` for abelian pro-étale sheaves, as a lemma for a local instance. -/
lemma hasExt_sheafProEtAb :
    HasExt.{u + 1} (Sheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}) :=
  inferInstance

attribute [local instance high] hasExt_moduleSheaf hasExt_sheafEtaleLift hasExt_sheafEtaleAb
  hasExt_sheafProEtAb

/-- The exact functor from the Library's étale sheaves of `R`-modules to abelian pro-étale sheaves:
universe lift of the coefficients, forgetting the module structure, and `ν^*`. -/
abbrev proEtaleFunctor :
    ModuleSheaf Y R ⥤ Sheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1} :=
  sheafLift R Y ⋙ Etale.sheafForget₂ (LiftRing R) Y ⋙ comparisonUpperStar AddCommGrpCat.{u + 1} Y

/-- The class `ℤ ⟶ ν^*(R_Y)` of the section `1`. -/
def proEtaleUnit :
    (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ (proEtaleFunctor R Y).obj (unitSheaf Y R) :=
  (constantIntIsoComparisonUpperStar Y).hom ≫ (comparisonUpperStar AddCommGrpCat.{u + 1} Y).map
    (Sheaf.constantIntToRing Y.smallEtaleTopology (Etale.terminalEtaleIsTerminal Y) (LiftRing R) ≫
      (Etale.sheafForget₂ (LiftRing R) Y).map (sheafLiftUnitSheafIso R Y).inv)

/-- **From `Ext` over `R` to pro-étale cohomology.** `Extᵠ(R_Y, F) ⟶ Hᵠ(Y_proét, ν^*(F↑))`,
`e ↦ u ∘ P(e)` for the exact functor `P = proEtaleFunctor R Y` and the class `u` of `1`. -/
def extToProEtaleH (F : ModuleSheaf Y R) (q : ℕ) :
    Abelian.Ext (unitSheaf Y R) F q →+ Sheaf.H ((proEtaleFunctor R Y).obj F) q :=
  (proEtaleFunctor R Y).mapExtComp (proEtaleUnit R Y) F q

/-- `extToProEtaleH` is bijective for a quasi-compact quasi-separated scheme: it is the composite of
the universe lift (bijective on `Ext`, as an exact fully faithful functor preserving injective
objects), the comparison of `Ext` over `ULift R` with abelian étale cohomology
(`Etale.bijective_mapExtComp_constantIntToRing`) and the comparison of étale with pro-étale
cohomology (`bijective_cohomologyComparison`). -/
theorem bijective_extToProEtaleH [CompactSpace Y] [QuasiSeparatedSpace Y] (F : ModuleSheaf Y R)
    (q : ℕ) : Function.Bijective (extToProEtaleH R Y F q) := by
  have h1 : Function.Bijective
      ((sheafLift R Y).mapExtComp (sheafLiftUnitSheafIso R Y).inv F q) :=
    (Langlands.CategoryTheory.ExtMapTransfer.bijective_mk₀_comp
      (sheafLiftUnitSheafIso R Y).inv _ q).comp
      ((sheafLift R Y).mapExt_bijective_of_preservesInjectiveObjects (unitSheaf Y R) F q)
  have h2 := Etale.bijective_mapExtComp_constantIntToRing (LiftRing R) Y
    ((sheafLift R Y).obj F) q
  have h3 := bijective_cohomologyComparison Y
    ((Etale.sheafForget₂ (LiftRing R) Y).obj ((sheafLift R Y).obj F)) q
  have key : ⇑(extToProEtaleH R Y F q) =
      ⇑(cohomologyComparison Y ((Etale.sheafForget₂ (LiftRing R) Y).obj
          ((sheafLift R Y).obj F)) q) ∘
        ⇑((Etale.sheafForget₂ (LiftRing R) Y).mapExtComp
          (Sheaf.constantIntToRing Y.smallEtaleTopology (Etale.terminalEtaleIsTerminal Y)
            (LiftRing R)) ((sheafLift R Y).obj F) q) ∘
        ⇑((sheafLift R Y).mapExtComp (sheafLiftUnitSheafIso R Y).inv F q) := by
    funext e
    simp only [Function.comp_apply]
    change _ = (comparisonUpperStar AddCommGrpCat.{u + 1} Y).mapExtComp
      (constantIntIsoComparisonUpperStar Y).hom _ q _
    rw [mapExtComp_mapExtComp, mapExtComp_mapExtComp, extToProEtaleH, proEtaleUnit]
    congr 1
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
  rw [key]
  exact h3.comp (h2.comp h1)

section Pullback

variable {Y' : Scheme.{u}} (e : Y' ≅ Y)

/-- `ν^* ∘ forget` commutes with the pullbacks along `e`, the pro-étale one being the pushforward
along `e⁻¹` (as `forgetComparisonUpperStarLowerStarIso` of weil-conjectures for `ℤ/ℓᵐ`). -/
def forgetComparisonLowerStarIso :
    (Etale.sheafForget₂ (LiftRing R) Y ⋙ comparisonUpperStar AddCommGrpCat.{u + 1} Y) ⋙
        ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv ≅
      Etale.upperStar (ModuleCat.{u + 1} (LiftRing R)) e.hom ⋙
        (Etale.sheafForget₂ (LiftRing R) Y' ⋙ comparisonUpperStar AddCommGrpCat.{u + 1} Y') :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft _ (upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).symm ≪≫
        comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} e.hom) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (Etale.upperStarForget₂ (LiftRing R) e.hom)) _ ≪≫
    Functor.associator _ _ _

/-- The comparison of the exact functor `proEtaleFunctor` with the pullbacks along `e`, through the
mate `liftUpperStarMate` of the lift of the coefficients with the pullback. -/
def proEtaleFunctorLowerStar :
    proEtaleFunctor R Y ⋙ ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv ⟶
      inverseImage e.hom R ⋙ proEtaleFunctor R Y' where
  app F := (forgetComparisonLowerStarIso R Y e).hom.app ((sheafLift R Y).obj F) ≫
      (Etale.sheafForget₂ (LiftRing R) Y' ⋙ comparisonUpperStar AddCommGrpCat.{u + 1} Y').map
        ((liftUpperStarMate R e.hom).app F)
  naturality {F G} f := by
    have h1 := (forgetComparisonLowerStarIso R Y e).hom.naturality ((sheafLift R Y).map f)
    have h2 := (liftUpperStarMate R e.hom).naturality f
    simp only [Functor.comp_map] at h1 h2 ⊢
    rw [reassoc_of% h1]
    simp only [Category.assoc, ← Functor.map_comp, h2]

lemma forgetComparisonLowerStarIso_hom_app
    (N : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))) :
    (forgetComparisonLowerStarIso R Y e).hom.app N =
      (upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).inv.app
          ((comparisonUpperStar AddCommGrpCat.{u + 1} Y).obj
            ((Etale.sheafForget₂ (LiftRing R) Y).obj N)) ≫
        (comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} e.hom).hom.app
          ((Etale.sheafForget₂ (LiftRing R) Y).obj N) ≫
        (comparisonUpperStar AddCommGrpCat.{u + 1} Y').map
          ((Etale.upperStarForget₂ (LiftRing R) e.hom).app N) := by
  simp only [forgetComparisonLowerStarIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
    asIso_hom, Category.id_comp, Category.comp_id, Category.assoc]

lemma proEtaleFunctorLowerStar_app (F : ModuleSheaf Y R) :
    (proEtaleFunctorLowerStar R Y e).app F =
      (forgetComparisonLowerStarIso R Y e).hom.app ((sheafLift R Y).obj F) ≫
        (Etale.sheafForget₂ (LiftRing R) Y' ⋙ comparisonUpperStar AddCommGrpCat.{u + 1} Y').map
          ((liftUpperStarMate R e.hom).app F) :=
  rfl

/-- **Compatibility of the units with pullback.** Pulling back the class `ℤ ⟶ P(R_Y)` of `1` along
`e` and comparing gives the class of `1` on `Y'` followed by `P` of `R_{Y'} ⟶ e^* R_Y`. -/
theorem proEtaleUnit_pullback :
    (constantIntIsoLowerStar e).hom ≫
        (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map (proEtaleUnit R Y) ≫
          (proEtaleFunctorLowerStar R Y e).app (unitSheaf Y R) =
      proEtaleUnit R Y' ≫ (proEtaleFunctor R Y').map (EtaleCohomologyExt.unitPullback e.hom R) := by
  have hu : ∀ Z : Scheme.{u}, proEtaleUnit R Z = (constantIntIsoComparisonUpperStar Z).hom ≫
      (comparisonUpperStar AddCommGrpCat.{u + 1} Z).map (etaleUnit R Z) := fun _ => rfl
  rw [proEtaleFunctorLowerStar_app, forgetComparisonLowerStarIso_hom_app, hu, hu,
    Functor.map_comp]
  simp only [Category.assoc]
  have n1 := (upperStarIsoLowerStarInv AddCommGrpCat.{u + 1} e).inv.naturality
    ((comparisonUpperStar AddCommGrpCat.{u + 1} Y).map (etaleUnit R Y))
  have n2 := (comparisonUpperStarUpperStarIso AddCommGrpCat.{u + 1} e.hom).hom.naturality
    (etaleUnit R Y)
  simp only [Functor.comp_map] at n1 n2
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% (unit_comparisonUpperStar_pullback e)]
  have key := congrArg (comparisonUpperStar AddCommGrpCat.{u + 1} Y').map
    (etaleUnit_pullback R e.hom)
  simp only [Functor.map_comp] at key
  simp only [Functor.comp_map, proEtaleFunctor]
  rw [key]

/-- **`extToProEtaleH` commutes with pullback along an isomorphism.** For `e : Y' ≅ Y`, the image
of the pullback `e ↦ α ∘ e^*(e)` of an `Ext` class (`α = unitPullback e.hom R`) is the pro-étale
pullback (pushforward along `e⁻¹`, read through `ℤ ≅ (e⁻¹)_* ℤ`) of its image, followed by the
comparison `proEtaleFunctorLowerStar`. -/
theorem extToProEtaleH_pullback (F : ModuleSheaf Y R) (q : ℕ)
    (x : Abelian.Ext (unitSheaf Y R) F q) :
    extToProEtaleH R Y' ((inverseImage e.hom R).obj F) q
        ((Abelian.Ext.mk₀ (EtaleCohomologyExt.unitPullback e.hom R)).comp
          (x.mapExactFunctor (inverseImage e.hom R)) (zero_add q)) =
      ((ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).mapExtComp (constantIntIsoLowerStar e).hom
          _ q (extToProEtaleH R Y F q x)).comp
        (Abelian.Ext.mk₀ ((proEtaleFunctorLowerStar R Y e).app F)) (add_zero q) := by
  have hL := mapExtComp_mapExtComp (inverseImage e.hom R) (proEtaleFunctor R Y')
    (EtaleCohomologyExt.unitPullback e.hom R) (proEtaleUnit R Y') F q x
  rw [extToProEtaleH, extToProEtaleH]
  refine hL.trans ?_
  rw [mapExtComp_mapExtComp, mapExtComp_comp_mk₀_app, Category.assoc, proEtaleUnit_pullback]

end Pullback

end Comparison

end Langlands.Geometry.EtaleProEtaleCohomologyComparison
