import Langlands.Geometry.ProEtaleGaloisActionUnitTransport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisActionModule
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeComponents
import WeilConjectures.TraceFormula.HomologyWeilLowerStar
import WeilConjectures.TraceFormula.Specialization.NearbyCompactSupportExchange

universe u

set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

section Comparison

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

private lemma lowerStarComp_hom_app_hom (s : Z ⟶ Y) (g : Y ⟶ X)
    (N : Dᵇc(Z.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((boundedConstructibleLowerStarComp ℓ s g).hom.app N).hom =
      (rightDerivedLowerStarComp (Profinite.padicAlgClRingObj ℓ) s.left g.left).hom.app N.obj := by
  have h := boundedConstructibleLowerStarCompOfEq_hom_app_hom ℓ s g (s ≫ g) rfl N
  simp [boundedConstructibleLowerStarCompOfEq, leftDerivedUpperStarCompOfEq,
    conjugateIsoEquiv, rightDerivedLowerStarComp] at h ⊢
  exact h

/-- Forgetting bounded constructibility carries unit transport to the ambient derived transport. -/
lemma boundedConstructibleUnitTransport_app_hom (g : Y ⟶ X) (s : Z ⟶ Y)
    {h : Z ⟶ X} (hs : s ≫ g = h) (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((boundedConstructibleUnitTransport ℓ g s hs).app M).hom =
      derivedUnitTransport (Profinite.padicAlgClRingObj ℓ) s.left
        (p := g.left) (q := g.left) (p₁ := h.left) (q₁ := h.left)
        (congrArg CommaMorphism.left hs) (congrArg CommaMorphism.left hs) M.obj := by
  subst hs
  simp only [boundedConstructibleUnitTransport, eqToHom_refl, Category.comp_id,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleLowerStar_map_hom,
    boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom',
    boundedConstructibleUpperStarComp_inv_app_hom, lowerStarComp_hom_app_hom]
  exact (derivedUnitTransport_rfl (Profinite.padicAlgClRingObj ℓ) s.left g.left g.left M.obj).symm

end Comparison

/-- Each element acts by unit transport along the corresponding morphism of the cover. -/
theorem galoisActionUnitTransport : GaloisActionUnitTransportStatement.{u} := by
  intro ℓ _ k _ _ _ X Y _ _ _ _ _ _ g _ _ _ Γ _ _ ρ hρ _ _ a
  have : IsFinite (ρ a ≫ g.left) := by rw [hρ]; infer_instance
  have : Etale (ρ a ≫ g.left) := by rw [hρ]; infer_instance
  have : IsFinite (ρ a) := IsFinite.of_comp _ g.left
  have : Etale (ρ a) := Etale.of_comp _ g.left
  ext M : 2
  ext1
  rw [boundedConstructibleGaloisAction_app_hom, boundedConstructibleUnitTransport_app_hom]
  exact (derivedUnitTransport_eq_derivedGaloisAction_app (Profinite.padicAlgClRingObj ℓ)
    g.left hρ a a (unitTransportHomotopyCompatible _ _ _)
    (galoisAction_eq_unitTransport _ _ hρ a) M.obj).symm

end Langlands.Geometry.LambdaAdicRealization
