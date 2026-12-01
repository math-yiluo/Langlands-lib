import Langlands.Geometry.EtaleInverseImageCoherence
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # Coefficient maps that factor through trivial transitions -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleInverseImage

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]

/-- Successive equality comparisons of inverse images compose to the equality comparison of the
composite equality. -/
@[reassoc]
theorem inverseImageCongr_hom_app_trans {X Z : Scheme.{u}} {f g k : Z ⟶ X} (e : f = g)
    (e' : g = k) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (inverseImageCongr R e).hom.app F ≫ (inverseImageCongr R e').hom.app F =
      (inverseImageCongr R (e.trans e')).hom.app F := by
  subst e e'
  simp [inverseImageCongr_refl]

/-- Equality comparisons along proofs of the same equality agree. -/
theorem inverseImageCongr_hom_app_eq {X Z : Scheme.{u}} {f g : Z ⟶ X} (e e' : f = g)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (inverseImageCongr R e).hom.app F = (inverseImageCongr R e').hom.app F :=
  rfl

/-- The composition comparison with an identity at the target base, in components. -/
theorem inverseImageComp_id_target_app {X Z : Scheme.{u}} (f : Z ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (inverseImageComp R (𝟙 X) f).hom.app F =
      (inverseImage f R).map ((inverseImageId R X).hom.app F) ≫
        (inverseImageCongr R (Category.comp_id f)).inv.app F := by
  have h := congrArg (fun t => t.app F) (inverseImageComp_id_target R f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  have h' := h.trans (Category.comp_id _)
  rw [← h', Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The composition comparison with an identity at the source base, in components. -/
theorem inverseImageComp_id_source_app {X Z : Scheme.{u}} (f : Z ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (inverseImageComp R f (𝟙 Z)).hom.app F =
      (inverseImageId R Z).hom.app ((inverseImage f R).obj F) ≫
        (inverseImageCongr R (Category.id_comp f)).inv.app F := by
  have h := congrArg (fun t => t.app F) (inverseImageComp_id_source R f)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  have h' := h.trans (Category.comp_id _)
  rw [← h', Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Let `B ∘ σ^*A` be the coefficient map of a composite of transitions `A` along `π` and `B`
along `σ`, and suppose the same composite also factors as a transition `A'` along `ψ`, followed
by `A`, followed by a transition `D_r` along `ρ`, where `ψ` and `ρ` are identities, `A'` is the
identity comparison and `D_r` is `c` times the identity comparison. Then `B ∘ σ^*A` is `c` times
`A` composed with the composition and equality comparisons `σ^*π^* ≅ (σ ≫ π)^* ≅ π^*`.

The three factorization hypotheses are the composition laws of a coefficient diagram for the
three composites, with the coefficient maps `D_ab` of the composite and `D_ar` of `A` followed by
`D_r`. -/
theorem comp_eq_of_trivial_factors {X Y : Scheme.{u}}
    (Fi : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (Fj : Sheaf Y.smallEtaleTopology (ModuleCat.{u} R))
    (π : Y ⟶ X) (σ : Y ⟶ Y) (χ ι' : Y ⟶ X) (ψ : X ⟶ X) (ρ : Y ⟶ Y)
    (A : (inverseImage π R).obj Fi ⟶ Fj) (B : (inverseImage σ R).obj Fj ⟶ Fj)
    (Dab : (inverseImage χ R).obj Fi ⟶ Fj) (A' : (inverseImage ψ R).obj Fi ⟶ Fi)
    (Dar : (inverseImage ι' R).obj Fi ⟶ Fj) (Dr : (inverseImage ρ R).obj Fj ⟶ Fj)
    (e1 : σ ≫ π = χ) (e2 : ι' ≫ ψ = χ) (e3 : ρ ≫ π = ι')
    (h1 : (inverseImageComp R π σ).hom.app Fi ≫ (inverseImageCongr R e1).hom.app Fi ≫ Dab =
      (inverseImage σ R).map A ≫ B)
    (h2 : (inverseImageComp R ψ ι').hom.app Fi ≫ (inverseImageCongr R e2).hom.app Fi ≫ Dab =
      (inverseImage ι' R).map A' ≫ Dar)
    (h3 : (inverseImageComp R π ρ).hom.app Fi ≫ (inverseImageCongr R e3).hom.app Fi ≫ Dar =
      (inverseImage ρ R).map A ≫ Dr)
    (eψ : ψ = 𝟙 X)
    (hA' : A' = (inverseImageCongr R eψ).hom.app Fi ≫ (inverseImageId R X).hom.app Fi)
    (eρ : ρ = 𝟙 Y) (c : ℕ)
    (hDr : Dr = c • ((inverseImageCongr R eρ).hom.app Fj ≫ (inverseImageId R Y).hom.app Fj))
    (h : σ ≫ π = π) :
    (inverseImage σ R).map A ≫ B =
      c • ((inverseImageComp R π σ).hom.app Fi ≫ (inverseImageCongr R h).hom.app Fi ≫ A) := by
  subst eψ eρ hA' hDr e3 e2
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at h2 h3
  -- `D_ar = c • (id_comp π) ≫ A`
  have h3' : Dar = c • ((inverseImageCongr R (Category.id_comp π)).hom.app Fi ≫ A) := by
    rw [inverseImageComp_id_source_app] at h3
    have hn := (inverseImageId R Y).hom.naturality A
    simp only [Functor.id_map] at hn
    rw [Preadditive.comp_nsmul, hn, Category.assoc, ← Preadditive.comp_nsmul] at h3
    have h3'' := (Iso.cancel_iso_hom_left ((inverseImageId R Y).app _) _ _).1 h3
    rw [← Preadditive.comp_nsmul, ← h3'', Iso.hom_inv_id_app_assoc]
  -- `D_ab = (comp_id) ≫ D_ar`
  have h2' : Dab = (inverseImageCongr R (Category.comp_id (𝟙 Y ≫ π))).hom.app Fi ≫ Dar := by
    rw [inverseImageComp_id_target_app, Category.assoc] at h2
    have h2'' := (Iso.cancel_iso_hom_left
      ((inverseImage (𝟙 Y ≫ π) R).mapIso ((inverseImageId R X).app Fi)) _ _).1 h2
    rw [← h2'', Iso.hom_inv_id_app_assoc]
  rw [← h1, h2', h3', Preadditive.comp_nsmul, Preadditive.comp_nsmul, Preadditive.comp_nsmul]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc, inverseImageCongr_hom_app_trans]

variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}

/-- The comparison `squareInverseImageMap` across a commuting square, as an isomorphism. -/
def squareInverseImageIso (p₁ : Y₁ ⟶ X₁) (p₂ : Y₂ ⟶ X₂) (f : X₂ ⟶ X₁) (f' : Y₂ ⟶ Y₁)
    (s : p₂ ≫ f = f' ≫ p₁) (M : Sheaf X₁.smallEtaleTopology (ModuleCat.{u} R)) :
    (inverseImage f' R).obj ((inverseImage p₁ R).obj M) ≅
      (inverseImage p₂ R).obj ((inverseImage f R).obj M) :=
  (projectionInverseImageIso R p₁ (f' ≫ p₁) f' rfl).app M ≪≫
    ((projectionInverseImageIso R f (f' ≫ p₁) p₂ s).app M).symm

@[simp] theorem squareInverseImageIso_hom (p₁ : Y₁ ⟶ X₁) (p₂ : Y₂ ⟶ X₂) (f : X₂ ⟶ X₁)
    (f' : Y₂ ⟶ Y₁) (s : p₂ ≫ f = f' ≫ p₁) (M : Sheaf X₁.smallEtaleTopology (ModuleCat.{u} R)) :
    (squareInverseImageIso R p₁ p₂ f f' s M).hom = squareInverseImageMap R p₁ p₂ f f' s M :=
  rfl

end Langlands.Geometry.EtaleInverseImage

namespace Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram

open CategoryTheory AlgebraicGeometry EtaleInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {J : Type*} [Category J] {S : J ⥤ Scheme.{u}ᵒᵖ}

/-- The coefficient maps of equal arrows of a coefficient diagram agree, through the equality
comparison of the inverse images. -/
theorem map_eq_of_eq (D : CoefficientDiagram R S) {i j : J} {x y : i ⟶ j} (hxy : x = y) :
    D.map x = (inverseImageCongr R (congrArg (fun t => (S.map t).unop) hxy)).hom.app (D.obj i) ≫
      D.map y := by
  subst hxy
  simp [inverseImageCongr_refl]

end Langlands.Geometry.EtaleGeometricDiagram.CoefficientDiagram
