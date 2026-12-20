import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.CameralScalarCover

/-! # Pulling the auxiliary cameral cover back to the original base -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral

universe u v

variable (K : Type u) [Field K] (D : BasedDatum.{v,u,u})

/-- Restriction of polynomials from the auxiliary toral Lie algebra. -/
abbrev auxiliaryRestriction :=
  toralMap K (Endoscopy.ConnectedCentreDatum.restrict D)

theorem auxiliaryRestriction_action (w : D.datum.weylGroup) :
    (auxiliaryRestriction K D).comp (toralAction K (datum D) (weylEquiv D w)) =
      (toralAction K D.datum w).comp (auxiliaryRestriction K D) := by
  apply toralAlgHom_ext
  intro x
  simp only [AlgHom.comp_apply, toralAction_linear, auxiliaryRestriction, toralMap_linear,
    restrict_weyl]

/-- Pullback along the map of characteristic bases induced by the regular embedding. -/
def auxiliaryBase :
    toralInvariants K (datum D) →ₐ[K] toralInvariants K D.datum :=
  ((auxiliaryRestriction K D).comp (toralInvariants K (datum D)).val).codRestrict
    (toralInvariants K D.datum) fun f w => by
      change toralAction K D.datum w (auxiliaryRestriction K D f.val) =
        auxiliaryRestriction K D f.val
      exact (DFunLike.congr_fun (auxiliaryRestriction_action K D w) f.val).symm.trans
        (congrArg (auxiliaryRestriction K D) (f.property (weylEquiv D w)))

/-- The original affine test viewed over the auxiliary characteristic base. -/
abbrev auxiliaryTest := parameterTest (auxiliaryBase K D).toRingHom

/-- The auxiliary extension preserves the cameral cover, the discriminant
and the monodromy of every free generic lift. -/
def AuxiliaryCameralCoverStatement : Prop :=
  ∀ (K : Type u) [Field K] (D : BasedDatum.{v,u,u}),
    (GoodCharacteristic K (base D) ↔ GoodCharacteristic K D.base) ∧
    auxiliaryBase K D (rootDiscriminant K (datum D)) = rootDiscriminant K D.datum ∧
    (GoodCharacteristic K D.base →
      ∀ A : Test K D.datum,
        ∃ e : coverRing K (datum D) ((auxiliaryTest K D).obj A) ≃+* coverRing K D.datum A,
          ∀ (f : toralAlgebra K (X D)) (z : (auxiliaryTest K D).obj A),
            e (f ⊗ₜ[toralInvariants K (datum D)] z) =
              auxiliaryRestriction K D f ⊗ₜ[toralInvariants K D.datum] (show A from z)) ∧
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K),
      IsCameralLift a x →
      ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
      let x₁ := x.comp (auxiliaryRestriction K D)
      IsCameralLift (a.comp (auxiliaryBase K D)) x₁ ∧
        ∃ h₁ : HasFreeOrbit (LaurentSeries K) (toralAction K (datum D)) x₁,
          cameralMonodromy (datum D) x₁ h₁ = auxiliaryWeyl D (cameralMonodromy D.datum x h)

end Langlands.Ngo.Local
