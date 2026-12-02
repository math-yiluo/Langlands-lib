import Langlands.MathlibBase
import Langlands.Sheaf.PointSectionsExtendScalarsStatement
import Langlands.Sheaf.UnitSectionsExtendScalars
import WeilConjectures.SixFunctors.ProEtale.GenericPoint
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.SepClosedProjective

/-!
# Sections over a separably closed point commute with extension of scalars to `ℚ̄_ℓ`

This module proves `Langlands.Sheaf.PointSectionsExtendScalarsStatement`
(`Langlands.Sheaf.pointSectionsExtendScalars`): for a separably closed field `k` and every
`𝒪̲_E`-module object `M` on `(Spec k)_proét`, the comparison
`ℚ̄_ℓ ⊗_{𝒪_E} Γ(Spec k, M) ⟶ Γ(Spec k, ℚ̄_ℓ ⊗_{𝒪_E} M)` is an isomorphism.

On a site, the sections over a final object `T` all of whose covering sieves contain the
identity form an exact strong monoidal functor on abelian sheaves: the sections over `T` of the
sheafification of a presheaf are those of the presheaf. Through `g ↦ g(1)` they are the sections
over the unit (`bijective_evalSection`), so the sections over the unit are strictly monoidal
(`bijective_tensorSectionsMap`). Every covering sieve of the final object of `(Spec k)_proét`
contains the identity when `k` is separably closed, and the unit is projective there. The general
theorem `UnitSectionsExtendScalars.isIso_comparison_app` then applies to the extension of scalars
along the composite `𝒪̲_E ⟶ ℚ̲̄_ℓ`, and `UnitSectionsExtendScalars.isIso_comparison_app_of_iso`
transfers the result to the extension of scalars in two steps `𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ` used by the
statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace Langlands.Sheaf.PointSectionsExtendScalarsProof

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-! ### Sections over a final object all of whose covering sieves are trivial -/

section Site

variable {X : Scheme.{u}}

/-- Evaluation at `T` of abelian presheaves on `X_proét` is strictly monoidal for the objectwise
tensor product. -/
def evaluationCoreMonoidal (T : X.ProEt) :
    ((evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _

/-- Evaluation at `T` of abelian presheaves on `X_proét`, as a monoidal functor. -/
@[instance_reducible]
def evaluationMonoidal (T : X.ProEt) :
    ((evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T)).Monoidal :=
  (evaluationCoreMonoidal T).toMonoidal

attribute [local instance] evaluationMonoidal

variable (T : X.ProEt)

/-- The sections over `T` of abelian sheaves on `X_proét`. -/
def sectionsAt :
    CategoryTheory.Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  sheafToPresheaf _ _ ⋙ (evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T)

instance : (sectionsAt T).Additive := by
  unfold sectionsAt
  infer_instance

/-- The maps `P(T) ⟶ P⁺(T)` from the sections of a presheaf to those of its sheafification. -/
def toSheafifyAt : (evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T) ⟶
    presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙ sectionsAt T where
  app P := (toSheafify (Scheme.ProEt.topology X) P).app (op T)
  naturality _ _ η :=
    NatTrans.congr_app (toSheafify_naturality (Scheme.ProEt.topology X) η) (op T)

variable {T} (hT : ∀ S : Sieve T, S ∈ Scheme.ProEt.topology X T → S (𝟙 T))

include hT in
lemma isIso_toSheafifyAt : IsIso (toSheafifyAt T) := by
  have (P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : IsIso ((toSheafifyAt T).app P) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (ProEtale.bijective_toSheafify_app_of_forall_id_mem hT P)
  exact NatIso.isIso_of_isIso_app _

/-- The sections over `T` lift the evaluation at `T` along sheafification. -/
@[instance_reducible]
def liftingSectionsAt : Localization.Lifting (presheafToSheaf (Scheme.ProEt.topology X)
    AddCommGrpCat.{u + 1}) (Scheme.ProEt.topology X).W
    ((evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T)) (sectionsAt T) :=
  haveI := isIso_toSheafifyAt hT
  ⟨(asIso (toSheafifyAt T)).symm⟩

/-- The sections over `T` of abelian sheaves form a monoidal functor, through which the
evaluation at `T` of presheaves factors along sheafification. -/
@[instance_reducible]
def sectionsAtMonoidal : (sectionsAt T).Monoidal :=
  letI := liftingSectionsAt hT
  Localization.Monoidal.functorMonoidalOfComp
    (presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})
    (Scheme.ProEt.topology X).W (sectionsAt T)
    ((evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T))

include hT in
lemma sectionsAtMonoidal_ε : letI := sectionsAtMonoidal hT
    ε (sectionsAt T) = (toSheafifyAt T).app (𝟙_ _) ≫
      (sectionsAt T).map (η (presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})) :=
  letI := liftingSectionsAt hT
  (Localization.Monoidal.functorMonoidalOfComp_ε
    (presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})
    (Scheme.ProEt.topology X).W (sectionsAt T)
    ((evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj (op T))).trans (Category.id_comp _)

/-- Over a final object `T`, a morphism from the constant presheaf `ℤ` is `n` times the image of
`1` over `T` in each degree `n`. -/
lemma app_const_eq (hTt : IsTerminal T) {P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (φ : (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ P)
    (U : X.ProEtᵒᵖ) (n : ℤ) :
    φ.app U (ULift.up n) = n • P.map (hTt.from U.unop).op (φ.app (op T) (ULift.up 1)) := by
  have hn : (ULift.up n : ULift.{u + 1} ℤ) = n • ULift.up 1 := by
    ext
    simp
  have h₂ := NatTrans.naturality_apply φ (hTt.from U.unop).op (ULift.up 1)
  rw [hn, map_zsmul]
  exact congrArg (n • ·) h₂

/-- Over a final object `T`, a morphism from the constant presheaf `ℤ` is determined by, and may
be prescribed by, the image of `1` over `T`. -/
lemma bijective_app_one (hTt : IsTerminal T) (P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    Function.Bijective
      fun φ : (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ P ↦
        φ.app (op T) (ULift.up 1) := by
  refine ⟨fun φ ψ h ↦ ?_, fun s ↦ ?_⟩
  · ext U n
    obtain ⟨n⟩ := n
    rw [app_const_eq hTt φ U n, app_const_eq hTt ψ U n]
    exact congrArg (fun x ↦ n • P.map (hTt.from U.unop).op x) h
  · let y : (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ P :=
      { app U := AddCommGrpCat.ofHom ((zmultiplesHom _ (P.map (hTt.from U.unop).op s)).comp
          AddEquiv.ulift.toAddMonoidHom)
        naturality U V g := by
          ext n
          simp only [Functor.const_obj_obj, Functor.const_obj_map, AddCommGrpCat.hom_comp,
            AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply,
            AddCommGrpCat.hom_id, AddMonoidHom.id_apply, zmultiplesHom_apply,
            AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_zsmul]
          rw [← Functor.map_comp_apply, show (hTt.from U.unop).op ≫ g = (hTt.from V.unop).op from
            Quiver.Hom.unop_inj (hTt.hom_ext _ _)] }
    refine ⟨y, ?_⟩
    change (1 : ℤ) • P.map (hTt.from T).op s = s
    rw [one_zsmul, show hTt.from T = 𝟙 T from hTt.hom_ext _ _, op_id, P.map_id]
    rfl

include hT in
lemma evalSection_eq (Y : CategoryTheory.Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})
    (g : 𝟙_ _ ⟶ Y) : letI := sectionsAtMonoidal hT
    UnitSectionsExtendScalars.evalSection (sectionsAt T) Y g =
      ((sheafificationAdjunction (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).homEquiv _ _
        (η (presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) ≫ g)).app (op T)
          (ULift.up 1) := by
  let := sectionsAtMonoidal hT
  change (ε (sectionsAt T) ≫ (sectionsAt T).map g).hom (ULift.up 1) = _
  rw [sectionsAtMonoidal_ε hT, Adjunction.homEquiv_unit]
  rfl

include hT in
/-- Over a final object `T` all of whose covering sieves contain the identity, the value
`g ↦ g(1)` identifies the sections over the unit of an abelian sheaf with its sections over
`T`. -/
lemma bijective_evalSection (hTt : IsTerminal T)
    (Y : CategoryTheory.Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    letI := sectionsAtMonoidal hT
    Function.Bijective (UnitSectionsExtendScalars.evalSection (sectionsAt T) Y) := by
  let := sectionsAtMonoidal hT
  let L := presheafToSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}
  have h₁ : Function.Bijective fun g : 𝟙_ _ ⟶ Y ↦ η L ≫ g :=
    ⟨fun g g' h ↦ (cancel_epi (η L)).1 h, fun g ↦ ⟨inv (η L) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  have h₂ := ((sheafificationAdjunction (Scheme.ProEt.topology X)
    AddCommGrpCat.{u + 1}).homEquiv (𝟙_ _) Y).bijective
  have h₃ := bijective_app_one hTt Y.obj
  have e : ⇑(UnitSectionsExtendScalars.evalSection (sectionsAt T) Y) =
      (fun φ : (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ Y.obj ↦
        φ.app (op T) (ULift.up 1)) ∘
        ((sheafificationAdjunction (Scheme.ProEt.topology X)
          AddCommGrpCat.{u + 1}).homEquiv (𝟙_ _) Y) ∘ (fun g ↦ η L ≫ g) :=
    funext (evalSection_eq hT Y)
  rw [e]
  exact h₃.comp (h₂.comp h₁)

include hT in
/-- Over a final object `T` all of whose covering sieves contain the identity, the map
`Hom(𝟙, Y) ⊗ Hom(𝟙, Z) ⟶ Hom(𝟙, Y ⊗ Z)` is bijective for all abelian sheaves `Y`, `Z`. -/
theorem bijective_tensorSectionsMap (hTt : IsTerminal T)
    (Y Z : CategoryTheory.Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    Function.Bijective (UnitSectionsExtendScalars.tensorSectionsMap Y Z) := by
  let := sectionsAtMonoidal hT
  exact UnitSectionsExtendScalars.bijective_tensorSectionsMap (sectionsAt T)
    (bijective_evalSection hT hTt) Y Z

end Site

/-! ### The point `Spec k` -/

section Point

open ProEtale ProEtale.CondensedRing PadicAlgCl MonObj

/- The condensed abelian groups carry the monoidal structure `Sheaf.monoidalCategory` in the
weil-conjectures statements used below; the general sheafified tensor product on abelian sheaves
over an essentially small site, visible here through transitive imports, is a different instance
that would otherwise be found first. -/
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] (E : FiniteIntermediateField ℓ)

/-- The inclusion `𝒪̲_E ⟶ ℚ̲̄_ℓ` of condensed rings on the point, the composite of
`𝒪̲_E ⟶ E̲` and `E̲ ⟶ ℚ̲̄_ℓ`. -/
abbrev integersToAlgCl :=
  padicIntegersToPadicSubfield (point k).left ℓ E ≫
    padicSubfieldRingObjToPadicAlgCl (point k).left ℓ E

/-- The extension of scalars along `𝒪̲_E ⟶ ℚ̲̄_ℓ` sends the multiplication by a scalar
`a ∈ 𝒪_E` on the unit to the multiplication by its image in `ℚ̄_ℓ`. -/
lemma regularIso_inv_comp_map (a : Shrink.{u + 1} (integers ℓ E.1)) :
    (UnitSectionsExtendScalars.regularIso (integersToAlgCl ℓ k E)).inv ≫
        (Mod.extendScalars (integersToAlgCl ℓ k E)).map
          (pointIntegersScalarsOp ℓ k E a).unop.asHom =
      (pointScalarsOp ℓ k (integersToULift ℓ E.1 a)).unop.asHom ≫
        (UnitSectionsExtendScalars.regularIso (integersToAlgCl ℓ k E)).inv := by
  let r := (shrinkRingEquiv ℓ E.1).symm a
  have h₁ : (pointIntegersScalarsOp ℓ k E a).unop = Mod.regularEndRingHom
      (Γ.mapFunctor (upperStarFromPoint (point k).left) (padicIntegersConstRingHom ℓ E r)) :=
    rfl
  have h₂ : (pointScalarsOp ℓ k (integersToULift ℓ E.1 a)).unop = Mod.regularEndRingHom
      (Γ.mapFunctor (upperStarFromPoint (point k).left)
        (Profinite.PadicAlgCl.constRingHom ℓ (algebraMap E.1 (PadicAlgCl ℓ) r))) :=
    rfl
  have hcomp : ∀ s, Γ.map (integersToAlgCl ℓ k E) s =
      Γ.map (padicSubfieldRingObjToPadicAlgCl (point k).left ℓ E)
        (Γ.map (padicIntegersToPadicSubfield (point k).left ℓ E) s) :=
    fun s ↦ Γ.ext (by rw [Γ.map_hom, Γ.map_hom, Γ.map_hom, Category.assoc])
  have h : Γ.map (integersToAlgCl ℓ k E)
      (Γ.mapFunctor (upperStarFromPoint (point k).left) (padicIntegersConstRingHom ℓ E r)) =
      Γ.mapFunctor (upperStarFromPoint (point k).left)
        (Profinite.PadicAlgCl.constRingHom ℓ (algebraMap E.1 (PadicAlgCl ℓ) r)) := by
    rw [hcomp, Γ.map_map_mapFunctor, Γ.map_map_mapFunctor, Γ_map_padicIntegersConstRingHom]
  rw [h₁, h₂, ← h]
  exact Mod.extendScalarsObjRegularIso_inv_comp_map (integersToAlgCl ℓ k E) _

end Point

end Langlands.Sheaf.PointSectionsExtendScalarsProof

namespace Langlands.Sheaf

open ProEtale ProEtale.CondensedRing PadicAlgCl MonObj PointSectionsExtendScalarsProof

/-- **Sections over a separably closed point commute with extension of scalars to `ℚ̄_ℓ`.**
For every `𝒪̲_E`-module object `M` on `(Spec k)_proét`, `k` separably closed, the comparison
`ℚ̄_ℓ ⊗_{𝒪_E} Γ(Spec k, M) ⟶ Γ(Spec k, ℚ̄_ℓ ⊗_{𝒪_E} M)` is an isomorphism. -/
theorem pointSectionsExtendScalars : PointSectionsExtendScalarsStatement.{u} := by
  intro ℓ _ k _ _ E M
  let X := (point k).left
  have hTt := Scheme.ProEt.isTerminalMkId X
  have hT : ∀ S : Sieve (Scheme.ProEt.mk (𝟙 X)),
      S ∈ Scheme.ProEt.topology X (Scheme.ProEt.mk (𝟙 X)) → S (𝟙 _) :=
    fun S hS ↦ Scheme.ProEt.id_mem_of_mem_topology_of_isSepClosed (L := k) (Iso.refl _) hS
  have hμ := bijective_tensorSectionsMap hT hTt
  have : Projective (𝟙_ (CategoryTheory.Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})) :=
    ProEtale.projective_tensorUnit_of_isSepClosed (k := k)
  have hc₂ : Function.Bijective fun b ↦ (pointScalarsOp ℓ k b).unop :=
    (bijective_pointUnitEndRingHom ℓ k).comp Equiv.ulift.bijective
  have hc₁ : ∀ t, ∃ a, (pointIntegersScalarsOp ℓ k E a).unop = End.of t := fun t ↦ by
    obtain ⟨r, hr⟩ := surjective_pointIntegersUnitEndRingHom ℓ k E (End.of t)
    exact ⟨shrinkRingEquiv ℓ E.1 r, (congrArg (pointIntegersUnitEndRingHom ℓ k E)
      ((shrinkRingEquiv ℓ E.1).symm_apply_apply r)).trans hr⟩
  exact UnitSectionsExtendScalars.isIso_comparison_app_of_iso (integersToULift ℓ E.1)
    (pointIntegersScalarsOp ℓ k E)
    (Mod.extendScalarsComp (padicIntegersToPadicSubfield (point k).left ℓ E)
      (padicSubfieldRingObjToPadicAlgCl (point k).left ℓ E))
    (UnitSectionsExtendScalars.regularIso (integersToAlgCl ℓ k E))
    (pointModExtendScalarsUnitIso ℓ k E) (regularIso_inv_comp_map ℓ k E)
    (pointModExtendScalarsUnitIso_inv_comp_map ℓ k E) hc₂.2 M
    (UnitSectionsExtendScalars.isIso_comparison_app (integersToAlgCl ℓ k E)
      (integersToULift ℓ E.1) (pointIntegersScalarsOp ℓ k E) (regularIso_inv_comp_map ℓ k E)
      hc₂ hμ hc₁ M)

end Langlands.Sheaf
