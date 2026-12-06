import WeilConjectures.PoincareDuality.ProperProjectionComp
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import Langlands.Correspondence.Laumon.ChartConeTensor
import Langlands.Tactic.KernelCongr

/-!
# The composition isomorphisms of derived pullbacks are monoidal
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance 50000] derivedTensorMonoidalUpperStar

variable {B₀ B₁ B₂ : Scheme.{u}} {p : B₀ ⟶ B₁} {q : B₁ ⟶ B₂} {pq : B₀ ⟶ B₂}

set_option maxHeartbeats 1000000 in
/-- The inverse of the composition isomorphism `L(pq)^* ≅ Lq^* ⋙ Lp^*` of a factorization
`p ≫ q = pq` is compatible with the tensorators. -/
theorem leftDerivedUpperStarCompOfEq_inv_app_tensor (h : p ≫ q = pq)
    (K M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B₂) Ab.{u + 1})
      (condensedRingObj Λ B₂))) :
    Functor.LaxMonoidal.μ L((p)^*⟦Λ⟧) (L((q)^*⟦Λ⟧).obj K) (L((q)^*⟦Λ⟧).obj M) ≫
        L((p)^*⟦Λ⟧).map (Functor.LaxMonoidal.μ L((q)^*⟦Λ⟧) K M) ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app (K ⊗ M) =
      ((leftDerivedUpperStarCompOfEq Λ h).inv.app K ⊗ₘ
          (leftDerivedUpperStarCompOfEq Λ h).inv.app M) ≫
        Functor.LaxMonoidal.μ L((pq)^*⟦Λ⟧) K M := by
  subst h
  have H : Functor.OplaxMonoidal.δ L((p ≫ q)^*⟦Λ⟧) K M ≫
      ((leftDerivedUpperStarComp Λ p q).hom.app K ⊗ₘ (leftDerivedUpperStarComp Λ p q).hom.app M) =
      (leftDerivedUpperStarComp Λ p q).hom.app (K ⊗ M) ≫
        Functor.OplaxMonoidal.δ (L((q)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)) K M := by
    kexact leftDerivedUpperStarComp_δ Λ p q K M
  have hμ : Functor.LaxMonoidal.μ L((p ≫ q)^*⟦Λ⟧) K M ≫
      (leftDerivedUpperStarComp Λ p q).hom.app (K ⊗ M) =
      ((leftDerivedUpperStarComp Λ p q).hom.app K ⊗ₘ (leftDerivedUpperStarComp Λ p q).hom.app M) ≫
        Functor.LaxMonoidal.μ (L((q)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)) K M := by
    rw [← cancel_mono (Functor.OplaxMonoidal.δ (L((q)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)) K M),
      Category.assoc, ← H, Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have h₂ : Functor.LaxMonoidal.μ (L((q)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)) K M ≫
      (leftDerivedUpperStarComp Λ p q).inv.app (K ⊗ M) =
      ((leftDerivedUpperStarComp Λ p q).inv.app K ⊗ₘ (leftDerivedUpperStarComp Λ p q).inv.app M) ≫
        Functor.LaxMonoidal.μ L((p ≫ q)^*⟦Λ⟧) K M := by
    rw [← cancel_epi ((leftDerivedUpperStarComp Λ p q).hom.app K ⊗ₘ
        (leftDerivedUpperStarComp Λ p q).hom.app M), ← reassoc_of% hμ, Iso.hom_inv_id_app,
      Category.comp_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
      id_tensorHom_id, Category.id_comp]
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h₂
  exact h₂

end Langlands.Henniart.Laumon
