import Langlands.GroupScheme.Lie.RelativeVector
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # The relative adjoint action from the representing equivalence -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

variable {S : Scheme.{u}} {G : GroupScheme S} {X : Over S}

@[reassoc (attr := simp)]
lemma infinitesimalMap_proj {T U : Over S} (f : T ⟶ U) :
    infinitesimalMap f ≫ infinitesimalProj U = infinitesimalProj T ≫ f := by
  apply Over.OverMorphism.ext
  exact Limits.prod.map_fst f.left (𝟙 dualSpec)

/-- Construct the relative Lie scheme with its conjugation action from an affine
representative of the identity kernel and its natural point equivalences. -/
def RelativeVector.ofPoints (ha : IsAffineHom X.hom)
    (p : ∀ T : Over S, (T ⟶ X) ≃ relativeKernel G T)
    (hp : ∀ {T U : Over S} (f : T ⟶ U) (x : U ⟶ X),
      (p T (f ≫ x)).val = infinitesimalMap f ≫ (p U x).val) : RelativeVector G := by
  let P := G.X ⊗ X
  let g : infinitesimal P ⟶ G.X := infinitesimalProj P ≫ fst G.X X
  let x := p P (snd G.X X)
  let y : relativeKernel G P := ⟨g * x.val * g⁻¹, by
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, x.property, mul_one, mul_inv_cancel]⟩
  let a : P ⟶ X := (p P).symm y
  have h : ∀ {T : Over S} (b : T ⟶ G.X) (v : T ⟶ X),
      (p T (lift b v ≫ a)).val =
        (infinitesimalProj T ≫ b) * (p T v).val * (infinitesimalProj T ≫ b)⁻¹ := by
    intro T b v
    rw [hp, show p P a = y from (p P).apply_symm_apply y]
    have hg : infinitesimalMap (lift b v) ≫ g = infinitesimalProj T ≫ b := by
      unfold g P
      rw [infinitesimalMap_proj_assoc, lift_fst]
    have hx : infinitesimalMap (lift b v) ≫ x.val = (p T v).val := by
      unfold x P
      rw [← hp, lift_snd]
    simp only [y, MonObj.comp_mul, GrpObj.comp_inv, hg, hx]
  refine ⟨X, ha, p, hp, schemeActionOfPointLaws (H := G) a ?_ ?_, h⟩
  · intro T v
    apply (p T).injective
    apply Subtype.ext
    rw [h, MonObj.comp_one, one_mul, inv_one, mul_one]
  · intro T b c v
    apply (p T).injective
    apply Subtype.ext
    simp only [h, MonObj.comp_mul, mul_inv_rev, mul_assoc]

end Langlands.GroupScheme.Lie
