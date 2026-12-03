import Langlands.AbelianScheme.ArtinianHodgeGlobalNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMFieldLieCotangent

/-! # The Hodge step and the actual field Lie covectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {κ : Type} [Field κ] (B : AbelianScheme (Spec (.of κ)))

private abbrev fieldSectionRingEquiv (k : Type) [Field k] : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv

local notation "σ" => fieldSectionRingEquiv κ

private def fieldLieDualTransport :
    Module.Dual Γ(Spec (.of κ), ⊤) Γ(B.Lie, ⊤) ≃+ Module.Dual κ (FieldLie κ B) where
  toFun f :=
    { toFun := fun x => σ (f x)
      map_add' := fun x y => by
        change σ (f (x + y)) = σ (f x) + σ (f y)
        rw [map_add f, map_add]
      map_smul' := fun c x => by
        let v : Γ(B.Lie, ⊤) := x
        change σ (f ((σ).symm c • v)) = c * σ (f v)
        rw [map_smul f, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  invFun g :=
    { toFun := fun x => (σ).symm (g x)
      map_add' := fun x y => by
        change (σ).symm (g (x + y)) = (σ).symm (g x) + (σ).symm (g y)
        rw [map_add g, map_add]
      map_smul' := fun c x => by
        let v : FieldLie κ B := x
        have h : (c • x : Γ(B.Lie, ⊤)) = ((σ c) • v : FieldLie κ B) := by
          change c • x = (σ).symm (σ c) • x
          rw [RingEquiv.symm_apply_apply]
        change (σ).symm (g (c • x : Γ(B.Lie, ⊤))) = c * (σ).symm (g x)
        rw [h, map_smul g, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] }
  left_inv f := by
    apply LinearMap.ext
    intro x
    exact (σ).symm_apply_apply (f x)
  right_inv g := by
    apply LinearMap.ext
    intro x
    exact (σ).apply_symm_apply (g x)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact map_add σ (f x) (g x)

variable [Algebra ℚ κ] (U : Scheme.AffineOpenCover.{0} B.X.left) [Finite U.I₀]

/-- The Hodge step over a field is linearly equivalent to covectors on the
actual global Lie sections, by evaluation of relative forms at the identity. -/
def fieldHodgeLieDualEquiv : hodgeF1 B.X.hom U ≃ₗ[κ] Module.Dual κ (FieldLie κ B) where
  toAddEquiv := (globalHodgeEquiv B U).symm.toAddEquiv.trans
    ((globalOneFormsCotangentEquiv B).toAddEquiv.trans
      ((affineCotangentLieDualEquiv B).toAddEquiv.trans (fieldLieDualTransport B)))
  map_smul' r p := by
    apply LinearMap.ext
    intro x
    let f := (globalHodgeEquiv B U).symm.toLinearMap
    let g := globalOneFormsAtIdentity B
    let e := GroupScheme.lieEval B.toGrp ⊤ (x : Γ(B.Lie, ⊤))
    change σ (e (g (f (r • p)))) = r * σ (e (g (f p)))
    rw [map_smul f, map_smul g]
    let θ : Γ(GroupScheme.cotangentAtIdentity B.toGrp, ⊤) := g (f p)
    change σ (e ((σ).symm r • θ)) = r * σ (e θ)
    rw [map_smul e, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]

@[simp] theorem fieldHodgeLieDualEquiv_apply (p : hodgeF1 B.X.hom U) (x : FieldLie κ B) :
    fieldHodgeLieDualEquiv B U p x = σ (hodgeLieEval U p x) := rfl

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra ℚ A]
  (β : Spec (.of κ) ⟶ Spec (.of F)) (i : A →ₐ[ℚ] End0 B)

/-- Evaluation on Lie sections identifies the rational pullback action on the
field Hodge step with the dual of the actual Lie action. -/
theorem fieldHodgeLieDualEquiv_action {I : Ideal κ} (hI : I * I = ⊥) (a : A)
    (p : hodgeF1 B.X.hom U) :
    fieldHodgeLieDualEquiv B U (liftedHodgeRationalPullback hI U U (i a).asHom p) =
      cmLieCovectorAction β B i a (fieldHodgeLieDualEquiv B U p) := by
  apply LinearMap.ext
  intro x
  change fieldHodgeLieDualEquiv B U (liftedHodgeRationalPullback hI U U (i a).asHom p) x =
    fieldHodgeLieDualEquiv B U p (fieldLieAction β B i.toRingHom a x)
  rw [fieldHodgeLieDualEquiv_apply, fieldHodgeLieDualEquiv_apply]
  let : CharZero κ := algebraRat.charZero κ
  exact congrArg σ (hodgeLieEval_rational hI U U β (i a).asHom p x)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
