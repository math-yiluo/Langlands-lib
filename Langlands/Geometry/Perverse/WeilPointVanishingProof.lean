import Langlands.Geometry.Perverse.WeilPointVanishing
import Langlands.Geometry.Perverse.WeilPointSectionsProof
import WeilConjectures.CategoryTheory.Endofunctor.FreeDerivedWeilResolution
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace
import WeilConjectures.WeilSheaf.HomologyShift
import WeilConjectures.WeilSheaf.ConstantTwistCohomology

/-! # Detecting zero derived Weil morphisms with the free resolution -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {L : D ⥤ C} {U : C ⥤ D} [L.Additive]
  {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]

private lemma surjective_precomp {B Y : C} (d : B ⟶ B)
    (a : R → (B ⟶ B)) (ha : ∀ c, a c ≫ d = d ≫ a c)
    (e : (B ⟶ Y) ≃+ V) (he : ∀ c g, e (a c ≫ g) = c • e g)
    (hz : ∀ g : B ⟶ Y, d ≫ g = 0 → g = 0) :
    ∀ g : B ⟶ Y, ∃ h, d ≫ h = g := by
  have hs (c : R) (x : V) : e.symm (c • x) = a c ≫ e.symm x := by
    apply e.injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let T : V →ₗ[R] V :=
    { toFun := fun x ↦ e (d ≫ e.symm x)
      map_add' := by intros; rw [map_add, Preadditive.comp_add, map_add]
      map_smul' := by
        intro c x
        change e (d ≫ e.symm (c • x)) = c • e (d ≫ e.symm x)
        rw [hs, ← Category.assoc, ← ha, Category.assoc, he] }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h : d ≫ e.symm x = 0 := e.injective (hx.trans (map_zero e).symm)
    exact e.symm.injective ((hz _ h).trans (map_zero _).symm)
  intro g
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) (e g)
  exact ⟨e.symm x, e.injective hx⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

private lemma vanish_of_resolution (adj : L ⊣ U) (d : U ⋙ L ⟶ U ⋙ L)
    (S K : C) (δ : S ⟶ (L.obj (U.obj S))⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (d.app S) (adj.counit.app S) δ ∈ distTriang C)
    (h₀ : ∀ f : S ⟶ K, U.map f = 0)
    {Y : C} (i : Y ≅ K⟦(-1 : ℤ)⟧)
    (h₁ : ∀ f : S ⟶ Y, U.map f = 0)
    (a : R → (S ⟶ S)) (e : (U.obj S ⟶ U.obj Y) ≃+ V)
    (he : ∀ c g, e (U.map (a c) ≫ g) = c • e g) (f : S ⟶ K) : f = 0 := by
  have hz : ∀ g : L.obj (U.obj S) ⟶ Y, d.app S ≫ g = 0 → g = 0 := by
    intro g hg
    obtain ⟨x, hx⟩ := Triangle.yoneda_exact₂ _ ht g hg
    change g = adj.counit.app S ≫ x at hx
    refine hx.trans ((adj.counit.naturality x).symm.trans ?_)
    rw [Functor.comp_map, h₁ x, Functor.map_zero, zero_comp]
  have sur := surjective_precomp (d.app S) (fun c ↦ L.map (U.map (a c)))
    (fun c ↦ d.naturality (a c)) ((adj.homAddEquiv _ _).trans e) (by
      intro c g
      change e (adj.homEquiv _ _ (L.map (U.map (a c)) ≫ g)) = c • e (adj.homEquiv _ _ g)
      rw [adj.homEquiv_naturality_left, he]) hz
  have hf : adj.counit.app S ≫ f = 0 := by
    refine (adj.counit.naturality f).symm.trans ?_
    rw [Functor.comp_map, h₀, Functor.map_zero, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ ht f hf
  let sh : shiftFunctor C (1 : ℤ) ⊣ shiftFunctor C (-1 : ℤ) :=
    (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨h, hh⟩ := sur (sh.homEquiv _ _ g ≫ i.inv)
  have h' : (d.app S)⟦1⟧' ≫ (sh.homEquiv _ _).symm (h ≫ i.hom) = g := by
    apply (sh.homEquiv _ _).injective
    rw [sh.homEquiv_naturality_left, Equiv.apply_symm_apply]
    rw [← Category.assoc, hh, Category.assoc, i.inv_hom_id, Category.comp_id]
  have hz' : δ ≫ (d.app S)⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ ht
  change f = δ ≫ g at hg
  rw [hg, ← h', ← Category.assoc, hz', zero_comp]

end

section

open _root_.DerivedCategory

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

private lemma geometric_equiv (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (P : C) [Projective (F.obj P)] (K : DerivedCategory C) :
    let S := singleFunctor C 0
    let U := F.mapDerivedCategory
    ∃ e : (U.obj (S.obj P) ⟶ U.obj K) ≃+ (F.obj P ⟶ F.obj ((homologyFunctor C 0).obj K)),
      ∀ (a : P ⟶ P) g, e (U.map (S.map a) ≫ g) = F.map a ≫ e g := by
  let S := singleFunctor C 0
  let U := F.mapDerivedCategory
  let H := homologyFunctor D 0
  let i := F.mapDerivedCategorySingleFunctor 0
  let j := singleFunctorCompHomologyFunctorIso D 0
  let b := (F.mapDerivedCategoryHomologyFunctorIso 0).app K
  let e := ((i.app P).homCongr (Iso.refl (U.obj K))).trans
    ((homSingleEquivOfProjective (F.obj P) 0 (U.obj K)).trans
    ((Iso.refl _).homCongr b.symm))
  have he (g : U.obj (S.obj P) ⟶ U.obj K) : e g =
      j.inv.app (F.obj P) ≫ H.map (i.inv.app P ≫ g) ≫ b.inv := by
    change 𝟙 _ ≫ (j.inv.app (F.obj P) ≫ H.map (i.inv.app P ≫ g ≫ 𝟙 _)) ≫ b.inv = _
    rw [Category.id_comp, Category.comp_id, Category.assoc]
  have add : ∀ g h, e (g + h) = e g + e h := by
    intro g h
    rw [he, he, he, Preadditive.comp_add, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]
  refine ⟨{ e with map_add' := add }, fun a g ↦ ?_⟩
  change e (U.map (S.map a) ≫ g) = F.map a ≫ e g
  have hi : i.inv.app P ≫ U.map (S.map a) = (singleFunctor D 0).map (F.map a) ≫ i.inv.app P :=
    (i.inv.naturality a).symm
  have hj : j.inv.app (F.obj P) ≫ H.map ((singleFunctor D 0).map (F.map a)) =
      F.map a ≫ j.inv.app (F.obj P) := (j.inv.naturality (F.map a)).symm
  rw [he, he, ← Category.assoc (i.inv.app P), hi, Category.assoc, H.map_comp,
    Category.assoc, ← Category.assoc (j.inv.app _), hj, Category.assoc]

end

attribute [local instance 1100] CategoryTheory.instOverClass

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

private def weilScalar (A : ProEtaleWeilSheaf k ℓ (Spec (.of k))) (c : PadicAlgCl ℓ) : A ⟶ A :=
  ObjectProperty.homMk
    { f := AdicSheaf.smul (ULift.up c) A.carrier
      h := by
        change (WeilSheaf.frobeniusPullback k ℓ (Spec (.of k))).map
            (AdicSheaf.smul (ULift.up c) A.carrier) ≫ A.str.hom =
          A.str.hom ≫ AdicSheaf.smul (ULift.up c) A.carrier
        unfold WeilSheaf.frobeniusPullback
        rw [AdicSheaf.adicLowerStar_map_smul, AdicSheaf.smul_comp] }

omit [Finite k] [Fact (ringChar k ≠ ℓ)] in
private lemma geometric_projective :
    Projective (AdicSheaf.unit ℓ (Spec (.of k) ↘ Spec (.of k)).geometricFiber) where
  factors {E X} f g _ := by
    have : Epi g.hom := inferInstanceAs (Epi ((AdicSheaf.forget _).map g))
    have sur := (ModuleCat.epi_iff_surjective ((Sheaf.Γ _ _).map g.hom)).1 inferInstance
    obtain ⟨x, hx⟩ := sur (globalSectionOfModHom f)
    obtain ⟨h, rfl⟩ := (bijective_globalSectionOfModHom E).2 x
    exact ⟨h, (bijective_globalSectionOfModHom X).1 ((globalSectionOfModHom_comp h g).trans hx)⟩

open CategoryTheory.Endofunctor.IsoAlgebra

local instance (priority := 20000) : HasDerivedCategory.{u + 1}
    (ProEtaleWeilSheaf k ℓ (Spec (.of k))) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 20000) : HasDerivedCategory.{u + 1}
    (AdicSheaf ℓ (Spec (.of k) ↘ Spec (.of k)).geometricFiber) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

set_option maxHeartbeats 600000 in
private lemma linear_sections (K : WeilComplex k ℓ (Spec (.of k))) :
    let A := WeilSheaf.adicConstant k ℓ (Spec (.of k))
    let H := K.cohomologyFrobeniusModule 0
    let U := (forget (WeilSheaf.frobeniusPullback k ℓ (Spec (.of k)))).mapDerivedCategory
    let S := _root_.DerivedCategory.singleFunctor (ProEtaleWeilSheaf k ℓ (Spec (.of k))) 0
    ∃ e : (U.obj (S.obj A.obj) ⟶ U.obj K.obj) ≃+ H.carrier,
      ∀ c g, e (U.map (S.map (weilScalar k ℓ A.obj c)) ≫ g) = c • e g := by
  let A := WeilSheaf.adicConstant k ℓ (Spec (.of k))
  let F := forget (WeilSheaf.frobeniusPullback k ℓ (Spec (.of k)))
  have : Projective (F.obj A.obj) := geometric_projective k ℓ
  obtain ⟨e, he⟩ := geometric_equiv F A.obj K.obj
  let G := (WeilComplex.homologySheaf 0).obj K
  let b : (AdicSheaf.unit ℓ _ ⟶ G.obj.carrier) ≃+ G.globalSections.carrier :=
    AddEquiv.ofBijective (AddMonoidHom.mk' adicGlobalSectionOfHom globalSectionOfModHom_add)
      (bijective_globalSectionOfModHom G.obj.carrier)
  refine ⟨e.trans b, fun c g ↦ ?_⟩
  refine (congrArg b (he (weilScalar k ℓ A.obj c) g)).trans ?_
  exact (congrArg adicGlobalSectionOfHom (AdicSheaf.smul_comp (ULift.up c) (e g))).trans
    (adicGlobalSectionOfHom_comp_smul (e g) c)

set_option maxHeartbeats 800000 in
theorem weilPointVanishing : WeilPointVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ K H h₀ h₁ f
  let A := WeilSheaf.adicConstant k ℓ (Spec (.of k))
  let S := WeilComplex.singleComplex 0 A
  let P := WeilSheaf.frobeniusPullback k ℓ (Spec (.of k))
  let U := (forget P).mapDerivedCategory
  have vanish (M : WeilComplex k ℓ (Spec (.of k))) (i : ℤ)
      (v : (WeilComplex.homologySheaf 0).obj M ≅ (WeilComplex.homologySheaf i).obj K)
      (h : ∀ x, (H i).frobenius x = x → x = 0) (g : S.obj ⟶ M.obj) : U.map g = 0 := by
    obtain ⟨e, hz, he⟩ := weilPointSections k ℓ M 0
    let w := WeilSheaf.globalSectionsEquivOfIso v
    let m : S ⟶ M := ObjectProperty.homMk g
    have hf := (he m).2
    refine e.injective (Eq.trans ?_ hz.symm)
    refine w.toLinearEquiv.injective (Eq.trans (h _ ?_) (map_zero _).symm)
    exact (w.map_frobenius _).symm.trans (congrArg w.toLinearEquiv hf)
  obtain ⟨-, -, -, -, -, -, -, d, δ, -, -, -, ht⟩ := exists_freeDerivedWeilResolution P
  obtain ⟨e, he⟩ := linear_sections k ℓ (K⟦(-1 : ℤ)⟧)
  apply ObjectProperty.hom_ext
  exact vanish_of_resolution (freeWeilDerivedAdjunction P) d S.obj K.obj (δ.app _) (ht _)
    (vanish K 0 (Iso.refl _) h₀)
    (((WeilComplex.objectProperty k ℓ (Spec (.of k))).ι.commShiftIso (-1 : ℤ)).app K)
    (vanish (K⟦(-1 : ℤ)⟧) (-1) (WeilComplex.homologySheafShiftIso K (-1) 0 (-1) rfl) h₁)
    (fun c ↦ (_root_.DerivedCategory.singleFunctor _ 0).map (weilScalar k ℓ A.obj c)) e he f.hom

end Langlands.Geometry.Perverse
