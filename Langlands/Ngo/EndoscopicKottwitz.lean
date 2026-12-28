import Langlands.Ngo.IntegralKottwitz
import Langlands.Ngo.Endoscopy.Stabilizer
import Langlands.Ngo.TorsionKottwitz

/-! # The endoscopic integral character test in geometric cocharacter coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Endoscopy Endoscopy.Nonstandard Endoscopy.LocalDuality
open Geometry.Building Geometry.Building.Kottwitz LocalGalois.Separable
universe u i y

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (.of F))} (D : BasedDatum.{i,u,y})
  (C : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F (SeparableClosure F) J))
local notation "K" => SeparableClosure F
local notation "U" => UnramifiedClosure F

/-- In the given chart, inertia acts through the Weyl group of the subsystem
cut out by `κ`. We only specify the image, so we can use the contravariant
coweight equivalence directly. -/
def HasEndoscopicInertia (κ : DualTorus D) : Prop :=
  ∀ σ : relativeInertia F U K, ∃ w : (kappaRootDatum D κ).weylGroup,
    ∀ y, torusAction F K J σ.val (C y) = C ((kappaWeyl D κ w).val.coweightEquiv y)

/-- Every unramified integral point of `N`, modulo integral points of `M`,
is represented by a cocharacter evaluated at an unramified root of unity
on which every ambient root is trivial. -/
def HasCentralRepresentatives (M N : IntegralModel ↥𝒪[F] F J.toGrp) : Prop :=
  ∀ b : torusKPoints F F J, (baseChangeCoeffEquiv F U J.toGrp).symm b ∈
      N.baseChangeUnramified.integralPoints →
    ∃ c : torusKPoints F F J, (baseChangeCoeffEquiv F U J.toGrp).symm (b / c) ∈
      M.baseChangeUnramified.integralPoints ∧
    ∃ (ζ : Uˣ) (y : D.Y), IsOfFinOrder ζ ∧
      (∀ j : D.I, ζ ^ D.datum.toLinearMap (D.datum.root j) y = 1) ∧
      GaloisPoint.relativeExtend F U K J.toGrp c = baseChangeCoeffEquiv F K J.toGrp
        (CocharacterUniformizer.cocharacterPoints K (baseChanged F K J) (C y)
          (Units.map (algebraMap U K).toMonoidHom ζ))
end

/-- The endoscopic point kills the Kottwitz classes of all integral points
when the inertia action and the central representatives use the same chart. -/
def EndoscopicKottwitzStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} (hJ : IsTorus J.toGrp)
    (D : BasedDatum.{i,u,y}) (κ : DualTorus D)
    (C : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F (SeparableClosure F) J))
    (ξ : fixedDual (torusAction F (SeparableClosure F) J)),
    (∀ y, ξ.val (ofAdd (C y)) = κ (ofAdd y)) → HasEndoscopicInertia D C κ →
    ∀ (M N : IntegralModel ↥𝒪[F] F J.toGrp) [GeometricallyConnected M.group.X.hom],
      M.IsSmooth → HasCentralRepresentatives D C M N → IntegralKottwitzTest N hJ ξ

end Langlands.Ngo
