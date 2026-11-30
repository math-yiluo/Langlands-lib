import Langlands.Geometry.Analytic.SemilinearEquivariantEtaleSite
import Langlands.Geometry.Analytic.SemilinearInducedContinuity
import Langlands.Geometry.Analytic.SemilinearInducedUniversal

/-! # Open-subgroup induction in the category of continuous semilinear actions -/

noncomputable section

open CategoryTheory Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (H : Subgroup G) (X : K.CompatibleAnalyticCategory.{u, max z v})
  (ρ : H →* Aut (withField.{u, max z v} K X))
  (hX : T2Space (underlyingSpaceFunctor.obj (withField.{u, max z v} K X)))
  (hρ : IsContinuousSemilinearAction ρ)

/-- Regard the given action and its continuity as a semilinear `H`-space. -/
def originalGSpace : SemilinearGSpace.{u, max z v} H :=
  ⟨originalAction H X ρ, hX, by
    have he : (originalAction H X ρ).ρAut = ρ :=
      MonoidHom.ext fun _ => Aut.ext (Iso.ext rfl)
    rw [he]
    exact hρ⟩

variable (χ : G →* Aut (op K)) (hH : IsOpen (H : Set G))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)

/-- The Hausdorff continuous semilinear `G`-space induced from an open
subgroup and a specified extension of the action on the field. -/
def inducedGSpace : SemilinearGSpace.{u, max z v} G :=
  ⟨inducedAction H X χ ρ hχ, t2Space_inducedPoints H X χ,
    isContinuousSemilinearAction_inducedAction H X χ ρ hχ hH hρ⟩

private abbrev subgroupInclusion : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩

/-- The identity-field induction unit in the continuous action category. -/
def continuousUnit : originalGSpace H X ρ hX hρ ⟶
    (SemilinearGSpace.res (subgroupInclusion H)).obj (inducedGSpace H X ρ hX hρ χ hH hχ) :=
  ObjectProperty.homMk (unit H X χ ρ hχ)

variable (Y : SemilinearGSpace.{u, max z v} G)

/-- The relative universal property in the continuous action categories.
Restrict along the unit and retain the requirement that the field
component intertwines all of the larger group's operators. -/
def continuousEquivariantHomEquiv :
    (inducedGSpace H X ρ hX hρ χ hH hχ ⟶ Y) ≃
    {f : originalGSpace H X ρ hX hρ ⟶ (SemilinearGSpace.res (subgroupInclusion H)).obj Y //
      ∀ g : G, (χ g).asIso.hom ≫ fieldProjection.map f.hom.hom =
        fieldProjection.map f.hom.hom ≫ fieldProjection.map (Y.obj.ρAut g).asIso.hom} := by
  let E := equivariantHomEquiv H X χ ρ hχ Y.obj.ρAut
  refine
    { toFun := fun p =>
        let q := E ⟨p.hom.hom, p.hom.comm⟩
        ⟨ObjectProperty.homMk ⟨q.val, q.property.1⟩, q.property.2⟩
      invFun := fun f =>
        let p := E.symm ⟨f.val.hom.hom, f.val.hom.comm, f.property⟩
        ObjectProperty.homMk ⟨p.val, p.property⟩
      left_inv := fun p => ObjectProperty.hom_ext _ (Action.Hom.ext
        (congrArg Subtype.val (E.symm_apply_apply ⟨p.hom.hom, p.hom.comm⟩)))
      right_inv := fun f => Subtype.ext (ObjectProperty.hom_ext _ (Action.Hom.ext
        (congrArg Subtype.val (E.apply_symm_apply
          ⟨f.val.hom.hom, f.val.hom.comm, f.property⟩)))) }

theorem continuousEquivariantHomEquiv_apply
    (p : inducedGSpace H X ρ hX hρ χ hH hχ ⟶ Y) :
    ((continuousEquivariantHomEquiv H X ρ hX hρ χ hH hχ Y) p).val =
      continuousUnit H X ρ hX hρ χ hH hχ ≫
        (SemilinearGSpace.res (subgroupInclusion H)).map p :=
  ObjectProperty.hom_ext _ (Action.Hom.ext rfl)

end Langlands.Analytic.SpaceOverField.SemilinearInduction
