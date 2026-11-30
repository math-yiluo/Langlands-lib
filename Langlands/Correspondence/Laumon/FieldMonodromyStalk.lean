import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import Langlands.Correspondence.Laumon.BoundaryGerm
import Mathlib.AlgebraicGeometry.Sites.Proetale
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseGaloisDescent

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

open ProEtale Scheme.FiniteEtale Scheme

section Field

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- The automorphism of the algebraically closed geometric point induced by `σ` on the
separable closure. -/
abbrev fieldGaloisSpecIso (σ : Gal(Ω/K)) :
    Spec (.of (AlgebraicClosure Ω)) ≅ Spec (.of (AlgebraicClosure Ω)) :=
  specMapIso (fieldGaloisLift K Ω σ).toRingEquiv

theorem fieldGaloisSpecIso_over (σ : Gal(Ω/K)) :
    (fieldGaloisSpecIso σ).hom ≫ fieldGeometricPoint K Ω = fieldGeometricPoint K Ω :=
  specMapIso_hom_comp_pointOfAlgebra _ _

/-- Field monodromy is restriction along the automorphism of the geometric point. -/
theorem fieldMonodromy_eq_resOver (G : LisseSheaf ℓ (Spec (.of K))) (σ : Gal(Ω/K)) :
    fieldMonodromy ℓ K Ω G σ =
      ((WeilCoefficients.toModuleCat ℓ).map
        ((resOver (WeilCoefficients.{u} ℓ) (fieldGaloisSpecIso σ).hom (fieldGaloisSpecIso_over σ)).app G.obj.X)).hom := by
  exact congrArg (fun f ↦ ((WeilCoefficients.toModuleCat ℓ).map f).hom)
    (LisseMonodromy.mono_galoisToAut_hom_app (universalLisseMonodromy ℓ (Spec (.of K)) Ω)
      (𝟙 (Spec (.of K))) (fieldGaloisLift K Ω σ) G)

private theorem fieldGeometricPoint_factor :
    specFieldMap Ω (AlgebraicClosure Ω) ≫ (fieldExtObj Ω (𝟙 (Spec (.of K)))).hom =
      fieldGeometricPoint K Ω := by
  change _ ≫ Spec.map _ ≫ 𝟙 _ = Spec.map _ ≫ 𝟙 _
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2

/-- Sections over the separable closure compute the stalk at the algebraically closed point. -/
def fieldSectionsStalkIso (G : LisseSheaf ℓ (Spec (.of K))) :
    G.obj.X.obj.obj (op (fieldExtObj Ω (𝟙 (Spec (.of K))))) ≅
      (lisseStalk ℓ (fieldGeometricPoint K Ω)).obj G := by
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K (K := Ω)
  have hclosed : specFieldMap Ω (AlgebraicClosure Ω)
      (IsLocalRing.closedPoint (AlgebraicClosure Ω)) = IsLocalRing.closedPoint Ω :=
    Subsingleton.elim _ _
  exact strictlyHenselianGermIso G.obj.X (specFieldMap K Ω ≫ 𝟙 _)
    (specFieldMap Ω (AlgebraicClosure Ω)) (fieldGeometricPoint_factor (K := K)) hclosed

private theorem fieldGaloisSpecIso_comp_specFieldMap (σ : Gal(Ω/K)) :
    (fieldGaloisSpecIso σ).hom ≫ specFieldMap Ω (AlgebraicClosure Ω) =
      specFieldMap Ω (AlgebraicClosure Ω) ≫ (fieldExtAut (𝟙 (Spec (.of K))) σ).left := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  ext x
  have hσ : algebraicClosureRestriction K Ω (fieldGaloisLift K Ω σ) = σ :=
    (MulEquiv.ofBijective _ (algebraicClosureRestriction_bijective K Ω)).apply_symm_apply σ
  have hx := AlgEquiv.restrictNormal_commutes (fieldGaloisLift K Ω σ) Ω x
  change algebraMap Ω (AlgebraicClosure Ω)
    (algebraicClosureRestriction K Ω (fieldGaloisLift K Ω σ) x) = _ at hx
  rw [hσ] at hx
  exact hx.symm

/-- The map computing a field stalk intertwines pullback of sections under `Spec σ` with
restriction under the action on the algebraically closed point. -/
theorem fieldSectionsStalkIso_hom_naturality (G : LisseSheaf ℓ (Spec (.of K))) (σ : Gal(Ω/K)) :
    G.obj.X.obj.map (fieldExtAut (𝟙 (Spec (.of K))) σ).op ≫
      (fieldSectionsStalkIso (Ω := Ω) G).hom =
    (fieldSectionsStalkIso (Ω := Ω) G).hom ≫
      (resOver (WeilCoefficients.{u} ℓ) (fieldGaloisSpecIso σ).hom (fieldGaloisSpecIso_over σ)).app G.obj.X := by
  exact liftedGerm_naturality G.obj.X (fieldExtAut (𝟙 (Spec (.of K))) σ)
    (fieldGaloisSpecIso σ).hom (fieldGaloisSpecIso_over σ)
    (specFieldMap Ω (AlgebraicClosure Ω)) fieldGeometricPoint_factor
    (specFieldMap Ω (AlgebraicClosure Ω)) fieldGeometricPoint_factor
    (fieldGaloisSpecIso_comp_specFieldMap σ).symm

section Pullback

variable {Y : Scheme.{u}} (g : Spec (.of K) ⟶ Y) [WeaklyEtale g] (F : LisseSheaf ℓ Y)

set_option backward.isDefEq.respectTransparency.types false in
private abbrev fieldLocalization (g : Spec (.of K) ⟶ Y) [WeaklyEtale g] :
    (Spec (.of K)).ProEt ⥤ Y.ProEt :=
  MorphismProperty.Over.map (P := @WeaklyEtale.{u}) (f := g) ⊤ inferInstance

/-- The separable-closure object over `Y` is the image under localization of the
separable-closure object over `Spec K`. -/
private def fieldExtObjMapIso :
    (fieldLocalization g).obj (fieldExtObj Ω (𝟙 (Spec (.of K)))) ≅ fieldExtObj Ω g :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (specFieldMap K Ω ≫ g) = (specFieldMap K Ω ≫ 𝟙 _) ≫ g
    simp)

private theorem fieldExtObjMapIso_naturality (σ : Gal(Ω/K)) :
    (fieldExtObjMapIso (Ω := Ω) g).hom ≫ fieldExtAut g σ =
      (fieldLocalization g).map (fieldExtAut (𝟙 (Spec (.of K))) σ) ≫
        (fieldExtObjMapIso (Ω := Ω) g).hom := by
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- For a weakly étale map from a field, sections over the separable closure are unchanged
by pulling the sheaf back to the field. -/
def fieldSectionsPullbackIso :
    F.obj.X.obj.obj (op (fieldExtObj Ω g)) ≅
      (F.upperStar ℓ g).obj.X.obj.obj (op (fieldExtObj Ω (𝟙 (Spec (.of K))))) := by
  let V := fieldExtObj Ω (𝟙 (Spec (.of K)))
  let η := (upperStarIsoLocalizationRestriction (WeilCoefficients.{u} ℓ) g inferInstance).symm
  exact F.obj.X.obj.mapIso (fieldExtObjMapIso g).op ≪≫
    (asIso (η.hom.app F.obj.X).hom).app (op V)

set_option backward.isDefEq.respectTransparency.types false in
/-- The localization comparison commutes with pullback by `Spec σ`. -/
theorem fieldSectionsPullbackIso_hom_naturality (σ : Gal(Ω/K)) :
    F.obj.X.obj.map (fieldExtAut g σ).op ≫ (fieldSectionsPullbackIso g F).hom =
      (fieldSectionsPullbackIso g F).hom ≫
        (F.upperStar ℓ g).obj.X.obj.map (fieldExtAut (𝟙 (Spec (.of K))) σ).op := by
  let L := fieldLocalization g
  let a := fieldExtAut (𝟙 (Spec (.of K))) σ
  let e := (fieldExtObjMapIso (Ω := Ω) g).hom
  let η := ((upperStarIsoLocalizationRestriction (WeilCoefficients.{u} ℓ) g
      inferInstance).inv.app F.obj.X).hom
  have he : F.obj.X.obj.map (fieldExtAut g σ).op ≫ F.obj.X.obj.map e.op =
      F.obj.X.obj.map e.op ≫ F.obj.X.obj.map (L.map a).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun f ↦ F.obj.X.obj.map f.op) (fieldExtObjMapIso_naturality g σ)
  have hη : F.obj.X.obj.map (L.map a).op ≫ η.app _ =
      η.app _ ≫ (F.upperStar ℓ g).obj.X.obj.map a.op := η.naturality a.op
  let q := η.app (op (fieldExtObj Ω (𝟙 (Spec (.of K)))))
  change _ ≫ (F.obj.X.obj.map e.op ≫ q) = (F.obj.X.obj.map e.op ≫ q) ≫ _
  calc
    _ = (F.obj.X.obj.map (fieldExtAut g σ).op ≫ F.obj.X.obj.map e.op) ≫ q :=
      (Category.assoc _ _ _).symm
    _ = (F.obj.X.obj.map e.op ≫ F.obj.X.obj.map (L.map a).op) ≫ q :=
      congrArg (· ≫ q) he
    _ = F.obj.X.obj.map e.op ≫ (F.obj.X.obj.map (L.map a).op ≫ q) :=
      Category.assoc _ _ _
    _ = F.obj.X.obj.map e.op ≫ (q ≫ (F.upperStar ℓ g).obj.X.obj.map a.op) :=
      congrArg (F.obj.X.obj.map e.op ≫ ·) hη
    _ = _ := (Category.assoc _ _ _).symm

/-- Sections over `Spec Ω` compute the generic stalk of the pullback. -/
def fieldPullbackStalkIso :
    F.obj.X.obj.obj (op (fieldExtObj Ω g)) ≅
      (lisseStalk ℓ (fieldGeometricPoint K Ω)).obj (F.upperStar ℓ g) :=
  fieldSectionsPullbackIso g F ≪≫ fieldSectionsStalkIso (F.upperStar ℓ g)

set_option backward.isDefEq.respectTransparency.types false in
/-- The generic stalk comparison transports the action on sections to restriction along the
automorphism of the algebraically closed point. -/
theorem fieldPullbackStalkIso_hom_naturality (σ : Gal(Ω/K)) :
    F.obj.X.obj.map (fieldExtAut g σ).op ≫ (fieldPullbackStalkIso g F).hom =
      (fieldPullbackStalkIso g F).hom ≫
        (resOver (WeilCoefficients.{u} ℓ) (fieldGaloisSpecIso σ).hom (fieldGaloisSpecIso_over σ)).app
          (F.upperStar ℓ g).obj.X := by
  let e := (fieldSectionsPullbackIso (Ω := Ω) g F).hom
  let q := (fieldSectionsStalkIso (Ω := Ω) (F.upperStar ℓ g)).hom
  let a := (F.upperStar ℓ g).obj.X.obj.map (fieldExtAut (𝟙 (Spec (.of K))) σ).op
  change _ ≫ (e ≫ q) = (e ≫ q) ≫ _
  calc
    _ = (_ ≫ e) ≫ q := (Category.assoc _ _ _).symm
    _ = (e ≫ a) ≫ q := congrArg (· ≫ q) (fieldSectionsPullbackIso_hom_naturality g F σ)
    _ = e ≫ (a ≫ q) := Category.assoc _ _ _
    _ = e ≫ (q ≫ _) := congrArg (e ≫ ·) (fieldSectionsStalkIso_hom_naturality (F.upperStar ℓ g) σ)
    _ = _ := (Category.assoc _ _ _).symm

end Pullback

end Field

end Langlands.Henniart.Laumon
