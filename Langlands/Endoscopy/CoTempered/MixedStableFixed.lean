import Langlands.Endoscopy.CoTempered.MixedStable

/-! # Stable transfer for twist-invariant packet vectors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank
open scoped Classical
universe t v k i g r o a w b

namespace MixedStable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}
    {W : Type w} [AddCommGroup W] [Module ℂ W]

variable {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ W}
    (A : Tests.{t,v,k,i,g,r,o,w,b} B F J)

/-- Identify a twisted character in its own degree using the principal
matching relation. Its other components vanish. -/
structure FixedEndpoint (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K) (w : W) : Prop where
  allowed : A.scope (B.P x).group
  fixed : (packet (tableFiber B (B.P x).group) (B.packet x)).mapDomain (change A.δ) =
    packet (tableFiber B (B.P x).group) (B.packet x)
  arthur : (B.P x).sArthur = 0
  ecr : D.ECR1 x
  inside : w ∈ A.grades
  source : ∀ j (e : A.group j = (B.P x).group), ∃ f,
    (D.L x).matching (D.L x).principal f (e ▸ A.test j) ∧ A.right j w = (D.L x).extendedTheta f
  outside : ∀ j, A.group j ≠ (B.P x).group → A.right j w = 0

end MixedStable

/-- Obtain one injective map intertwining the ordinary and twisted Jacquet
operators and identifying compatible endpoints with twist-invariant unsigned vectors. -/
def MixedStableFixedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [AddCommGroup W] [Module ℂ W]
    {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ W}
    (A : MixedStable.Tests.{t,v,k,i,g,r,o,w,b} B F J),
    ∃ (S : Submodule ℂ (TableIrr B →₀ ℂ)) (hs : ∀ v ∈ S, complexEnd F v ∈ S)
      (M : S →ₗ[ℂ] W), Function.Injective M ∧
      (∀ v, M ((complexEnd F).restrict hs v) = J (M v)) ∧
      ∀ (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K) (w : W), MixedStable.FixedEndpoint A D x w →
        ∃ h : packet (tableFiber B (B.P x).group) (B.packet x) ∈ S, M ⟨_,h⟩ = w

#check MixedStableFixedStatement
end Langlands.Endoscopy.CoTempered
