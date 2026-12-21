import Langlands.Stabilization.Conventions.Hyperspecial
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality

/-! # Reducing the twisted hyperspecial condition -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.Weighted

universe u

private theorem pointIdentity {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints.mapEquiv (Iso.refl G) = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro x
  change x ≫ 𝟙 G.X = x
  rw [Category.comp_id]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

attribute [local instance] groupAffine pointTopology

theorem mwHyperspecial_of_stable (δ : G ≅ G) (A : PinnedLevel G)
    (h : (rationalPoints.mapEquiv δ) '' (A.model.integralPoints : Set (rationalPoints G)) =
      (A.model.integralPoints : Set (rationalPoints G)))
    (hp : A.correctable δ) : mwHyperspecial δ := by
  let U : TwistedUnit (TwistedSpace.ofAut (rationalPoints.mapEquiv δ)) := {
    K := A.model.integralPoints
    isOpen := A.model.isOpen_integralPoints_localField
    isCompact := A.model.isCompact_integralPoints_localField
    origin := 1
    normalizes := by
      change (fun k => k * 1) '' _ = (fun k => 1 * rationalPoints.mapEquiv δ k) '' _
      simpa only [mul_one, one_mul, Set.image_id'] using h.symm }
  refine ⟨A, U, rfl, ?_⟩
  change A.correctable (δ ≪≫ G.innerIso 1)
  have he : δ ≪≫ G.innerIso 1 = δ := by
    apply Iso.ext
    rw [Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  rwa [he]

theorem PinnedLevel.correctable_refl (A : PinnedLevel G) : A.correctable (Iso.refl G) := by
  refine ⟨1, SplitPinning.Iso.refl A.data.pinning, Subgroup.one_mem _, ?_⟩
  apply Iso.ext
  change 𝟙 _ = _
  rw [Iso.trans_hom, innerIso_one_hom, Category.comp_id, Functor.mapIso_hom,
    Iso.refl_hom, CategoryTheory.Functor.map_id]

theorem hyperspecial : HyperspecialStatement.{u} := by
  intro F _ _ _ _ G _
  refine ⟨mwHyperspecial_of_stable, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [pointIdentity]
    rfl
  · rintro ⟨A, _⟩
    exact ⟨A⟩
  · rintro ⟨A⟩
    apply mwHyperspecial_of_stable _ A _ A.correctable_refl
    rw [pointIdentity]
    exact Set.image_id' _
  · rintro δ ⟨A, _⟩ hG
    let p := A.data.pinning
    exact ⟨hG, p.torus, p.inclusion, p.isSplitTorus, p.isMaximalTorus⟩

end Langlands.Stabilization.Conventions
