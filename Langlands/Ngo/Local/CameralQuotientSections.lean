import Langlands.AlgebraicGeometry.AffineDefect
import Langlands.Ngo.Local.LieDefect

/-! # Equivariant comparison on the affine cameral disc -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v z

open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Local
open Defect

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)
  [Module.Finite (PowerSeries K) (cameralAlgebra a)]

/-- The scheme map associated to the normalization homomorphism. -/
abbrev cameralNormalizationMap := Affine.specMap (normalizationMap a).toRingHom

/-- The structural morphism of the cameral scheme over the coefficient field. -/
abbrev cameralStructure := Affine.base K (PowerSeries K) (cameralAlgebra a)

/-- The sheaf quotient on the cameral scheme gives the same space as the
quotient of normalized functions by the image of cameral functions. -/
def cameralSectionsEquiv :
    NormalizationDefectSections (cameralStructure a) (cameralNormalizationMap a) ≃ₗ[K]
      normalizationQuotient a :=
  (Affine.quotientEquiv K (normalizationMap a)).symm

@[simp] theorem cameralSectionsEquiv_project (b : normalizedCameral a) :
    cameralSectionsEquiv a (Affine.project K (normalizationMap a) b) =
      Submodule.Quotient.mk b :=
  (Affine.quotientEquiv K (normalizationMap a)).symm_apply_apply (Submodule.Quotient.mk b)

/-- Pullback of functions by the inverse Weyl translation uses the algebra action at `w`. -/
theorem cameralNormalizationSquare (w : P.weylGroup) :
    Affine.specMap (normalizedAction a w).toRingHom ≫ cameralNormalizationMap a =
      cameralNormalizationMap a ≫ Affine.specMap (cameralAction a w).toRingHom := by
  unfold cameralNormalizationMap Affine.specMap
  refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
  ext t : 2
  exact normalizedAction_map a w t

theorem cameralSectionsEquiv_pull (w : P.weylGroup)
    (x : NormalizationDefectSections (cameralStructure a) (cameralNormalizationMap a)) :
    cameralSectionsEquiv a (pull (cameralNormalizationSquare a w) x) =
      quotientAction a w (cameralSectionsEquiv a x) := by
  refine ((Affine.project_surjective K (normalizationMap a)).forall (p := fun z =>
    cameralSectionsEquiv a (pull (cameralNormalizationSquare a w) z) =
      quotientAction a w (cameralSectionsEquiv a z))).mpr ?_ x
  intro b
  have ht := Affine.project_natural K (normalizationMap a) (cameralAction a w).toRingHom
    (normalizedAction a w).toRingHom (cameralNormalizationSquare a w) b
  exact (congrArg (cameralSectionsEquiv a) ht).trans
    ((cameralSectionsEquiv_project a (normalizedAction a w b)).trans
      (congrArg (quotientAction a w) (cameralSectionsEquiv_project a b).symm))

section Restriction

variable {U V : Scheme.{u}} {y : U ⟶ Spec (.of K)} {ξ : V ⟶ U}
  {f : Spec (.of (cameralAlgebra a)) ⟶ U} {p : Spec (.of (normalizedCameral a)) ⟶ V}
  (h : p ≫ ξ = cameralNormalizationMap a ≫ f) (hy : f ≫ y = cameralStructure a)

/-- Restriction from a global normalization square to a framed cameral disc. -/
def restrictCameralSections : NormalizationDefectSections y ξ →ₗ[K] normalizationQuotient a :=
  (cameralSectionsEquiv a).toLinearMap.comp (linear h hy)

include h hy in
theorem restrictCameralSections_action (w : P.weylGroup) {r : U ⟶ U} {s : V ⟶ V}
    (k : s ≫ ξ = ξ ≫ r) (ky : r ≫ y = y)
    (hf : f ≫ r = Affine.specMap (cameralAction a w).toRingHom ≫ f)
    (hp : p ≫ s = Affine.specMap (normalizedAction a w).toRingHom ≫ p)
    (x : NormalizationDefectSections y ξ) :
    restrictCameralSections a h hy (normalizationDefectMap r s k ky x) =
      quotientAction a w (restrictCameralSections a h hy x) := by
  change cameralSectionsEquiv a (pull h (pull k x)) =
    quotientAction a w (cameralSectionsEquiv a (pull h x))
  exact (congrArg (cameralSectionsEquiv a)
    (pull_square h k (cameralNormalizationSquare a w) h hf hp x)).trans
      (cameralSectionsEquiv_pull a w (pull h x))

end Restriction
end Langlands.Ngo.Local
