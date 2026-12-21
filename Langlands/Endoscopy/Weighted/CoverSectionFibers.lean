import Langlands.Endoscopy.Weighted.CoverFiberCoordinates

/-! # The distinguished point of a product fibre -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverProduct

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Test

variable {S U : Scheme.{u}} (b : U ⟶ S)

private theorem restrict_iff (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    b ≫ x.left = b ≫ (1 : Over.mk (𝟙 S) ⟶ G.X).left ↔ baseChangeSectionHom b G x = 1 := by
  rw [← map_one (baseChangeSectionHom b G), ← (baseChangeBasePointsEquiv b G).injective.eq_iff]
  constructor
  · intro h
    apply Over.OverMorphism.ext
    rwa [baseChangeBasePointsEquiv_left, baseChangeBasePointsEquiv_left,
      baseChangeSectionHom_fst, baseChangeSectionHom_fst]
  · intro h
    have h' := congrArg (fun p => p.left) h
    rwa [baseChangeBasePointsEquiv_left, baseChangeBasePointsEquiv_left,
      baseChangeSectionHom_fst, baseChangeSectionHom_fst] at h'

private theorem restrict_product (Z H : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ (Z ⊗ H).X) :
    b ≫ x.left = b ≫ (1 : Over.mk (𝟙 S) ⟶ (Z ⊗ H).X).left ↔
      baseChangeSectionHom b Z (productPointsEquiv Z H _ x).1 = 1 ∧
      baseChangeSectionHom b H (productPointsEquiv Z H _ x).2 = 1 := by
  let r : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (by simp)
  have h (G : GroupScheme S) (y : Over.mk (𝟙 S) ⟶ G.X) :
      b ≫ y.left = b ≫ (1 : Over.mk (𝟙 S) ⟶ G.X).left ↔ r ≫ y = 1 := by
    rw [← MonObj.comp_one r]
    exact ⟨fun hy => Over.OverMorphism.ext hy, fun hy => congrArg (fun p => p.left) hy⟩
  rw [← restrict_iff, ← restrict_iff, h (Z ⊗ H), h Z, h H,
    ← (productPointsEquiv Z H (Over.mk b)).injective.eq_iff, productPointsEquiv_naturality,
    map_one, Prod.mk.injEq]
  rfl

end Test

variable {R : Type u} [CommRing R] {k : Type u} [CommRing k] [Algebra R k]
    {Z H G : GroupScheme (Spec (CommRingCat.of R))}
    (z : Z ⟶ G) (i : H ⟶ G) (hz : IsCentral z)

/-- A pair in the fibre reduces to the distinguished point exactly when each
component reduces to the identity. -/
theorem sectionCoordinates (hfin : IsFinite (prodHom z i (hz.commute_values _)).hom.hom.left)
    (het : Etale (prodHom z i (hz.commute_values _)).hom.hom.left)
    (t : rationalPoints G) (ht : baseChangeSectionHom (Spec.algebraMap R k) G t = 1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.FormallyEtale R B ∧
      ∃ (e : {p : rationalPoints Z × rationalPoints H // multiply z i hz _ p = t} ≃
          (B →ₐ[R] R)) (b : B →ₐ[R] k), ∀ p, (Algebra.ofId R k).comp (e p) = b ↔
        baseChangeSectionHom (Spec.algebraMap R k) Z p.val.1 = 1 ∧
        baseChangeSectionHom (Spec.algebraMap R k) H p.val.2 = 1 := by
  let f := prodHom z i (hz.commute_values _)
  let r := Spec.algebraMap R k
  have h : r ≫ (1 : rationalPoints (Z ⊗ H)).left ≫ f.hom.hom.left = r ≫ t.left := by
    have h₁ : (1 : rationalPoints (Z ⊗ H)) ≫ f.hom.hom = 1 := MonObj.one_comp _
    rw [← Over.comp_left, h₁]
    exact ((restrict_iff r G t).mpr ht).symm
  obtain ⟨B, inst, alg, hB, d, b, hd⟩ :=
    fiberCoordinates f.hom.hom hfin het t (1 : rationalPoints (Z ⊗ H)) h
  refine ⟨B, inst, alg, hB, (pairFiber z i hz t).trans d, b, ?_⟩
  intro p
  have hp : productPointsEquiv Z H _ (pairFiber z i hz t p).val = p.val :=
    (productPointsEquiv Z H _).apply_symm_apply _
  rw [Equiv.trans_apply, hd, restrict_product, hp]

end Langlands.Endoscopy.Weighted.RationalLie.CoverProduct
