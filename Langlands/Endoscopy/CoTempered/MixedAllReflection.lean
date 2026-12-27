import Langlands.Endoscopy.CoTempered.MixedAllDeterminant
import Langlands.Endoscopy.CoTempered.SignedNormalization
import Langlands.Endoscopy.Tempered.DeterminantCovarianceStatement

/-! # Good reflection covariance for mixed induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllReflection
open Langlands.Endoscopy.Classification PacketCoordinates Tempered.InducedLabels
open scoped Classical
set_option autoImplicit false
universe t v k i g r o a f l

/-- A component character compatible with the parabolic and a common Weyl
integral for each good reflection. -/
def Sign {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) : Prop :=
  ∃ χ : (B.group x).X →* ℂˣ,
    (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
    (∀ z : (R.model p).P, (χ z.val : ℂ) =
      if ((R.model p).project z).2 ∈ (B.group p.residual).identity then 1 else -1) ∧
    ∀ j, B.C.goodType (B.P x).group (p.gl j) → ReflectionIntegral R p χ j

/-- Derive covariance for the residual determinant partners using the signed
Levi identities and the geometry of the good reflections. -/
def AllReflectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (τ : B.S.DetTwist (B.P p.residual).group) (_ : B.Action p.residual τ),
    B.C.kind (B.P x).group = .evenO →
    (∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) →
    D.ECR2 p.residual → (B.packet p.residual).ConstantOnFibers → SignedData R p →
    ReflectionChart.{t,v,k,i,g,r,o,a,f,l} R p → Sign R p →
    MixedAllDeterminant.Reflection R p τ

#check Sign
#check AllReflectionStatement
end Langlands.Endoscopy.CoTempered.MixedAllReflection
