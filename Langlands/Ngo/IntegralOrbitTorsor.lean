import Langlands.Ngo.OrdinaryCosetMass

/-! # Integral conjugacy and simple transitivity on Lie cosets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open Endoscopy.StableOrbit Endoscopy.Weighted Endoscopy.TwistedConjugacy
universe u
attribute [local instance] RelativeVector.affine

namespace Nonstandard.ReductiveLieOrbit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J : CommGroupScheme (Spec (.of F))}
  (d : ReductiveLieOrbit J) (M : IntegralModel ↥𝒪[F] F J.toGrp)
  (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]

local notation "H" => d.G.affinePoints (CommAlgCat.of F L)
local notation "U" => Subgroup.map (MulEquiv.toMonoidHom (baseChangeCoeffEquiv F L d.G))
  (IntegralModel.integralPoints (d.model.baseChangeValued L))

/-- The given model cuts out the inverse image of the integral ambient group
under the coefficient stabilizer inclusion. -/
def IntegralStabilizer : Prop :=
  let c := (baseChangeCoeffEquiv F L J.toGrp).trans
    (coefficientStabilizerEquiv L d.lie.adjointAction d.point d.centralizer)
  ∀ j, (c j).val ∈ U ↔ j ∈ (M.baseChangeValued L).integralPoints

/-- Each integral inverse translate of the marked Lie point is an inverse
translate by an integral element. -/
def HasIntegralOrbit : Prop :=
  letI := actionOnSections L d.lie.adjointAction
  let x := (fixedSection L d.point).val
  ∀ g : H, g⁻¹ • x ∈ lieIntegralTest d.model d.integralLie d.lie L →
    ∃ b ∈ U, g⁻¹ • x = b⁻¹ • x

end Nonstandard.ReductiveLieOrbit

/-- The two integral point tests for the torsor calculation of Ngô §8.5.8. -/
def IntegralOrbitTorsorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} (d : ReductiveLieOrbit J)
    (M : IntegralModel ↥𝒪[F] F J.toGrp) (L : Type u) [Field L] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] (ρ : L ≃ₐ[F] L)
    (a : MulAction (PicardPoints M L) (LieCosets d L)) (τ : LieCosets d L ≃ LieCosets d L),
    d.point ∈ d.model.integralLiePoints d.integralLie d.lie →
    CosetLaws d M L ρ a τ →
    letI := a
    (∀ x y : LieCosets d L, ∃! p : PicardPoints M L, p • x = y) ↔
      d.IntegralStabilizer M L ∧ d.HasIntegralOrbit L

end Langlands.Ngo
