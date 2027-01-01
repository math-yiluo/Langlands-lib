import Langlands.GroupScheme.KottwitzKillingCoversStatement
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleProductFactors
import Langlands.GroupScheme.RelativeInnerForm
import Langlands.GroupScheme.GaloisCocycleRefinement

/-! # Inner comparisons on finite products -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.KottwitzCoverComparison
open GaloisCocycle

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {G H A : GroupScheme (Spec (CommRingCat.of k))}

/-- The comparison changes by a source conjugation for every coefficient automorphism. -/
def Inner (e : LocalGroupIso G H (cover k L)) : Prop :=
  ∀ σ : L ≃ₐ[k] L, ∃ c : cover k L ⟶ G.X,
    ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k L) (x : U ⟶ G.X),
      e.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = e.toFun (a ≫ arrow k L σ) x

theorem Inner.ofIso (e : G ≅ H) : Inner (LocalGroupIso.ofIso e (cover k L)) := by
  intro σ
  refine ⟨1, fun a x => ?_⟩
  rw [MonObj.comp_one, one_mul, inv_one, mul_one]
  rfl

theorem Inner.symm {e : LocalGroupIso G H (cover k L)} (he : Inner e) : Inner e.symm := by
  intro σ
  obtain ⟨c, hc⟩ := he σ
  refine ⟨(e.toFun (𝟙 _)) c⁻¹, fun a x => ?_⟩
  apply (e.toFun (a ≫ arrow k L σ)).injective
  rw [← hc]
  have ha := e.naturality a (𝟙 _) c⁻¹
  rw [Category.comp_id] at ha
  rw [← ha, GrpObj.comp_inv]
  simp only [LocalGroupIso.symm, map_mul, map_inv, MulEquiv.apply_symm_apply]
  group

theorem Inner.trans {e : LocalGroupIso G H (cover k L)} {f : LocalGroupIso H A (cover k L)}
    (he : Inner e) (hf : Inner f) : Inner (e.trans f) := by
  intro σ
  obtain ⟨c, hc⟩ := he σ
  obtain ⟨d, hd⟩ := hf σ
  refine ⟨e.symm.toFun (𝟙 _) d * c, fun a x => ?_⟩
  have ha := e.symm.naturality a (𝟙 _) d
  rw [Category.comp_id] at ha
  rw [LocalGroupIso.trans_toFun, LocalGroupIso.trans_toFun, ← hd, ← hc,
    MonObj.comp_mul, ← ha]
  simp only [LocalGroupIso.symm, map_mul, map_inv, MulEquiv.apply_symm_apply]
  group

theorem Inner.refine [Normal k L] {M : Type u} [Field M] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M] {e : LocalGroupIso G H (cover k L)} (he : Inner e) :
    Inner (e.refine (coverMap k L M)) := by
  intro σ
  obtain ⟨c, hc⟩ := he (σ.restrictNormal L)
  refine ⟨coverMap k L M ≫ c, fun a x => ?_⟩
  rw [LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, ← Category.assoc a _ c,
    hc, Category.assoc a (arrow k M σ), arrow_coverMap, Category.assoc]

section Product
variable {I : Type u} [Finite I] {C D : I → GroupScheme (Spec (CommRingCat.of k))}
  (e : ∀ t, LocalGroupIso (D t) (C t) (cover k L))

/-- Form the finite product comparison coordinate by coordinate on test points. -/
def product : LocalGroupIso (pi D) (pi C) (cover k L) where
  toFun {U} a := (piPointsEquiv D U).trans <|
    (MulEquiv.piCongrRight fun t => (e t).toFun a).trans (piPointsEquiv C U).symm
  naturality {U V} b a x := by
    apply (piPointsEquiv C V).injective
    rw [piPointsEquiv_naturality C]
    funext t
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.piCongrRight_apply,
      piPointsEquiv_naturality, LocalGroupIso.naturality]

theorem product_proj {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k L)
    (x : U ⟶ (pi D).X) (t : I) :
    (product e).toFun a x ≫ (Pi.π C t).hom.hom = (e t).toFun a (x ≫ (Pi.π D t).hom.hom) := by
  simp only [product, MulEquiv.trans_apply, piPointsEquiv_symm_π, MulEquiv.piCongrRight_apply,
    piPointsEquiv_apply]

theorem product_inclusion (t : I) {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k L)
    (x : U ⟶ (D t).X) :
    (product e).toFun a (x ≫ (piFactorInclusionHom D t).hom.hom) =
      (e t).toFun a x ≫ (piFactorInclusionHom C t).hom.hom := by
  apply (piPointsEquiv C U).injective
  funext j
  rw [piPointsEquiv_apply, piPointsEquiv_apply, product_proj]
  by_cases h : t = j
  · subst j
    rw [piFactorInclusionHom_points_self, piFactorInclusionHom_points_self]
  · rw [piFactorInclusionHom_points_ne _ _ _ h, piFactorInclusionHom_points_ne _ _ _ h, map_one]

theorem inner_product (he : ∀ t, Inner (e t)) : Inner (product e) := by
  intro σ
  choose c hc using fun t => he t σ
  refine ⟨(piPointsEquiv D _).symm c, fun a x => ?_⟩
  apply (piPointsEquiv C _).injective
  funext j
  rw [piPointsEquiv_apply, piPointsEquiv_apply, product_proj, product_proj,
    MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, piPointsEquiv_symm_π,
    hc j]

end Product
end Langlands.GroupScheme.KottwitzCoverComparison
