import Langlands.AlgebraicGeometry.CondensedQbarFiberScalars
import WeilConjectures.AlgebraicGeometry.CondensedQbarFunctionCoefficients
import WeilConjectures.CategoryTheory.ModuleObjects.Linear

/-! # Evaluation of scalar actions on geometric fibres -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

namespace FiberScalars

section Transport

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {R : C} {S : D} {T : E} [MonObj R] [MonObj S] [MonObj T]

/-- A section of the source ring acts after applying the functor by a single
section of the target ring, independent of the module. -/
private def CarriesScalars (F : Mod C R ⥤ Mod D S) : Prop :=
  ∀ σ : 𝟙_ C ⟶ R, ∃ τ : 𝟙_ D ⟶ S, ∀ (M : Mod C R) (f : M ⟶ M),
    f.hom = Mod.globalSmul σ M → (F.map f).hom = Mod.globalSmul τ (F.obj M)

private theorem comp {F : Mod C R ⥤ Mod D S} {G : Mod D S ⥤ Mod E T}
    (hF : CarriesScalars F) (hG : CarriesScalars G) : CarriesScalars (F ⋙ G) := by
  intro σ
  obtain ⟨τ, hτ⟩ := hF σ
  obtain ⟨υ, hυ⟩ := hG τ
  exact ⟨υ, fun M f hf => hυ _ _ (hτ M f hf)⟩

private theorem ofIso {F G : Mod C R ⥤ Mod D S} (e : F ≅ G)
    (hG : CarriesScalars G) : CarriesScalars F := by
  intro σ
  obtain ⟨τ, hτ⟩ := hG σ
  refine ⟨τ, fun M f hf => ?_⟩
  have h := congrArg (fun g => g.hom) (e.hom.naturality f)
  change (F.map f).hom ≫ (e.hom.app M).hom = (e.hom.app M).hom ≫ (G.map f).hom at h
  rw [hτ M f hf] at h
  have hi : IsIso (e.hom.app M).hom := (Mod.forget S).map_isIso (e.hom.app M)
  exact (cancel_mono (e.hom.app M).hom).mp (h.trans (Mod.smulHom_naturality τ _).symm)

private theorem mapMod (R : C) [MonObj R] (F : C ⥤ D) [F.LaxMonoidal] :
    CarriesScalars (F.mapMod R) := by
  refine fun σ => ⟨Functor.LaxMonoidal.ε F ≫ F.map σ, fun M f hf => ?_⟩
  exact (congrArg F.map hf).trans (Mod.globalSmul_mapMod F σ M).symm

private theorem comap {B : C} [MonObj B] (g : B ⟶ R) [IsMonHom g] [IsIso g] :
    CarriesScalars (Mod.comap g) := by
  refine fun σ => ⟨σ ≫ inv g, fun M f hf => ?_⟩
  rw [Mod.globalSmul_comap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact hf

private theorem regularAction [BraidedCategory C] [IsCommMonObj R]
    (f : Mod.regular R ⟶ Mod.regular R) :
    (Mod.smulNatTrans (show 𝟙_ C ⟶ R from η[R] ≫ f.hom)).app (Mod.regular R) = f := by
  apply Mod.regular_hom_ext
  let σ : 𝟙_ C ⟶ R := η[R] ≫ f.hom
  change η[R] ≫ Mod.globalSmul σ (Mod.regular R) = σ
  have h : Mod.regularLift (Mod.regular R) η[R] = 𝟙 _ := by
    apply Mod.regular_hom_ext
    erw [Mod.one_comp_regularLift]
    exact (Category.comp_id _).symm
  refine (Mod.comp_regularLift_hom σ (Mod.regular R) η[R]).symm.trans ?_
  rw [h]
  exact Category.comp_id _

end Transport

variable (ℓ : ℕ) [Fact ℓ.Prime]

private def underlying (K : Type u) [Field K] [IsAlgClosed K] :
    Modules ℓ (Spec (.of K)) ⥤ Mod Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl ℓ))) := by
  let A := condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))
  let S := sheafToPresheaf (Scheme.ProEt.topology (Spec (.of K))) Ab.{u + 1}
  let E := (evaluation (Spec (.of K)).ProEtᵒᵖ Ab.{u + 1}).obj
    (Opposite.op (Scheme.ProEt.mk (𝟙 (Spec (.of K)))))
  let V := Mod.comap (D := Ab.{u + 1}) (inv (fieldCoefficientIso K ℓ).hom.hom)
  exact (S ⋙ E).mapMod A ⋙ V

private theorem carries (X : Scheme.{u}) (x : X) :
    CarriesScalars (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) (geometricPoint X x) ⋙
      underlying ℓ (AlgebraicClosure (X.residueField x))) := by
  unfold CondensedRing.upperStar underlying
  apply comp
  · apply comp (mapMod _ _)
    exact ofIso (Mod.extendScalarsIsoComapInv _) (comap _)
  · have h := comap (inv (fieldCoefficientIso (AlgebraicClosure (X.residueField x)) ℓ).hom.hom)
    exact comp (mapMod _ _) h

private def ordinaryFiber :
    Mod Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl ℓ))) ⥤
      ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ordinary (ULift.{u + 1} (PadicAlgCl ℓ)) ⋙
    ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.symm.toRingHom :
      PadicAlgCl ℓ →+* ULift.{u + 1} (PadicAlgCl ℓ))

private theorem ordinary_smul
    (τ : 𝟙_ Ab.{u + 1} ⟶ AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl ℓ)))
    (M : Mod Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl ℓ))))
    (f : M ⟶ M) (hf : f.hom = Mod.globalSmul τ M) :
    (ordinaryFiber ℓ).map f = (τ (ULift.up (1 : ℤ))).down • 𝟙 ((ordinaryFiber ℓ).obj M) := by
  apply ModuleCat.hom_ext
  ext m
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hf) m

private theorem commonScalar (X : Scheme.{u}) (x : X)
    (a : PadicAlgCl.finiteIntermediateFieldValued ℓ X) :
    ∃ r : PadicAlgCl ℓ, ∀ M : Modules ℓ X,
      (fiber ℓ X x).map ((coefficientFunctionAction ℓ X a).app M) =
        r • 𝟙 ((fiber ℓ X x).obj M) := by
  obtain ⟨τ, hτ⟩ := carries ℓ X x (η[coeff ℓ X] ≫ (condensedQbarScalar ℓ X a).asHom.hom)
  refine ⟨(τ (ULift.up (1 : ℤ))).down, fun M => ?_⟩
  unfold fiber fieldFiber
  exact ordinary_smul ℓ τ _ _
    (hτ M ((coefficientFunctionAction ℓ X a).app M) rfl)

private theorem value_of_smul {R : Type*} [CommRing R] {C : Type*} [Category* C]
    (F : C ⥤ ModuleCat.{u} R) {A : C} (c : F.obj A ≃ₗ[R] R) (f : A ⟶ A)
    (r : R) (h : F.map f = r • 𝟙 _) :
    regularScalarValue F c f = r := by
  rw [regularScalarValue_def, h]
  change c (r • c.symm 1) = r
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, _root_.mul_one]

private theorem evaluation (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (a : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (x : X) (M : Modules ℓ X) :
    (fiber ℓ X x).map ((coefficientFunctionAction ℓ X a).app M) =
      a.1 x • 𝟙 ((fiber ℓ X x).obj M) := by
  obtain ⟨r, hr⟩ := commonScalar ℓ X x a
  have h := hr (Mod.regular (coeff ℓ X))
  unfold coefficientFunctionAction at h
  rw [regularAction] at h
  have hreg := (condensedQbar_canonical_coefficient_properties ℓ X).fiber_scalar
    (Scheme.ProEt.mk (𝟙 X)) x a
  unfold condensedQbarCanonicalFiberData at hreg
  have he : r = a.1 x :=
    (value_of_smul _ (fiberRegularCoordinates ℓ X x) _ r h).symm.trans hreg
  rw [← he]
  exact hr M

private theorem lift {R : Type*} [CommRing R] {C : Type*} [Category* C]
    (G H : C ⥤ ModuleCat.{u} R)
    (α : G ⋙ forget₂ _ Ab ⟶ H ⋙ forget₂ _ Ab)
    (h : ∀ (M : C) (r : R), ∃ f : M ⟶ M, G.map f = r • 𝟙 _ ∧ H.map f = r • 𝟙 _) :
    ∃! β : G ⟶ H, Functor.whiskerRight β (forget₂ _ Ab) = α := by
  let F := forget₂ (ModuleCat.{u} R) Ab.{u}
  let b (M : C) : G.obj M ⟶ H.obj M := ModuleCat.ofHom
    { toFun := α.app M
      map_add' := map_add (α.app M).hom
      map_smul' := fun r m => by
        obtain ⟨f, hG, hH⟩ := h M r
        have e := α.naturality f
        simp only [Functor.comp_map, hG, hH] at e
        exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) m }
  have hb (M : C) : F.map (b M) = α.app M := by rfl
  let β : G ⟶ H :=
    { app := b
      naturality := fun M N f => by
        apply F.map_injective
        rw [F.map_comp, F.map_comp, hb, hb]
        exact α.naturality f }
  refine ⟨β, ?_, ?_⟩
  · exact NatTrans.ext (funext hb)
  · intro δ hδ
    apply NatTrans.ext
    funext M
    apply F.map_injective
    exact (NatTrans.congr_app hδ M).trans (hb M).symm

end FiberScalars

theorem condensedQbarFiberScalars : CondensedQbarFiberScalarsStatement.{u} := by
  intro ℓ _ X _
  refine ⟨FiberScalars.evaluation ℓ X, ?_⟩
  intro F x y α
  apply FiberScalars.lift _ _ α
  intro M r
  have hr : _root_.IsIntegral ℚ_[ℓ] r := Algebra.IsIntegral.isIntegral r
  let a : PadicAlgCl.finiteIntermediateFieldValued ℓ X :=
    ⟨ContinuousMap.const _ r,
      ⟨IntermediateField.adjoin ℚ_[ℓ] {r}, IntermediateField.adjoin.finiteDimensional hr,
        fun _ => IntermediateField.subset_adjoin ℚ_[ℓ] _ (Set.mem_singleton r)⟩⟩
  exact ⟨(coefficientFunctionAction ℓ X a).app M,
    FiberScalars.evaluation ℓ X a x M, FiberScalars.evaluation ℓ X a y M⟩

end Langlands.AlgebraicGeometry
