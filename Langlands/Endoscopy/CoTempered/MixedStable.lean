import Langlands.Endoscopy.CoTempered.TableDerivative
import Langlands.Endoscopy.ECR.StableSubspace
import Langlands.Endoscopy.ECR.DeterminantTests

/-! # Stable transfer from descent on matched tests -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank
open scoped Classical
universe t v k i g r o a w b

namespace MixedStable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}
    {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- Restrict to one group and divide by the index of the identity component. -/
def ordinary (B : PacketTable.{t,v,k,i,g,r,o} K) (H : B.C.G) (h : B.S.ConnectedTest H) :
    (TableIrr B →₀ ℂ) →ₗ[ℂ] ℂ :=
  ((B.C.kind H).index : ℂ)⁻¹ • (LinearMap.proj h.val).comp ((B.S.realize H).comp
    (Finsupp.lcomapDomain (tableFiber B H) (tableFiber B H).injective))

/-- The simultaneous determinant twist of the classical coordinates. -/
def change (δ : ∀ H, B.S.DetTwist H) (p : TableIrr B) : TableIrr B :=
  ⟨p.1,(δ p.1).twist p.2⟩

/-- Tests over a fixed range of groups. The right evaluations are on twisted
characters. Descent is only required on finite sets of representations. -/
structure Tests (B : PacketTable.{t,v,k,i,g,r,o} K)
    (F : Module.End ℕ (TableIrr B →₀ ℕ)) (J : Module.End ℂ W) where
  scope : B.C.G → Prop
  δ : ∀ H, B.S.DetTwist H
  split : ∀ H, scope H → B.S.ComponentTests H
  independent : ∀ H, scope H → LinearIndependent ℂ (B.S.theta H)
  closed : ∀ p q : TableIrr B, scope p.1 → F (Finsupp.single p 1) q ≠ 0 → scope q.1
  comm : ∀ p q : TableIrr B, F (Finsupp.single (change δ p) 1) (change δ q) =
    F (Finsupp.single p 1) q
  grades : Submodule ℂ W
  lower : ∀ w ∈ grades, J w ∈ grades
  R : Type b
  group : R → B.C.G
  test : ∀ j, B.S.ConnectedTest (group j)
  right : R → W →ₗ[ℂ] ℂ
  cover : ∀ H, scope H → ∀ h : B.S.ConnectedTest H,
    ∃ j, ordinary B (group j) (test j) = ordinary B H h
  total : ∀ w ∈ grades, (∀ j, right j w = 0) → w = 0
  descent : ∀ (j : R) (s : Finset (TableIrr B)) (u : Finset W),
    ∃ (n : ℕ) (q : Fin n → R) (c : Fin n → ℂ),
      (∀ p ∈ s, scope p.1 →
        ordinary B (group j) (test j) (complexEnd F (Finsupp.single p 1)) =
          ∑ l, c l * ordinary B (group (q l)) (test (q l)) (Finsupp.single p 1)) ∧
      ∀ w ∈ u, w ∈ grades → right j (J w) = ∑ l, c l * right (q l) w

variable {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ W}
    (A : Tests.{t,v,k,i,g,r,o,w,b} B F J)

/-- Identify a twisted character in its own degree using the principal
matching relation. Its other components vanish. -/
structure Endpoint (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K) (w : W) : Prop where
  allowed : A.scope (B.P x).group
  action : Nonempty (B.Action x (A.δ (B.P x).group))
  arthur : (B.P x).sArthur = 0
  ecr : D.ECR1 x
  inside : w ∈ A.grades
  source : ∀ j (e : A.group j = (B.P x).group), ∃ f,
    (D.L x).matching (D.L x).principal f (e ▸ A.test j) ∧ A.right j w = (D.L x).extendedTheta f
  outside : ∀ j, A.group j ≠ (B.P x).group → A.right j w = 0

end MixedStable

/-- Obtain one injective map intertwining the ordinary and twisted Jacquet
operators and identifying every compatible endpoint. -/
def MixedStableStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [AddCommGroup W] [Module ℂ W]
    {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ W}
    (A : MixedStable.Tests.{t,v,k,i,g,r,o,w,b} B F J),
    ∃ (S : Submodule ℂ (TableIrr B →₀ ℂ)) (hs : ∀ v ∈ S, complexEnd F v ∈ S)
      (M : S →ₗ[ℂ] W), Function.Injective M ∧
      (∀ v, M ((complexEnd F).restrict hs v) = J (M v)) ∧
      ∀ (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K) (w : W), MixedStable.Endpoint A D x w →
        ∃ h : packet (tableFiber B (B.P x).group) (B.packet x) ∈ S, M ⟨_,h⟩ = w

#check MixedStableStatement
end Langlands.Endoscopy.CoTempered
