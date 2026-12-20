import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.CoTempered.OppositeEigenvaluesStatement

/-! # The one-summand test on a local packet table -/

noncomputable section
namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace Classification.PacketTable.Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)

/-- Flip every block. In a one-block presentation this represents `u₁`. -/
def flipAll : p.Word where
  flip := fun _ => 1
  perm := Equiv.refl _
  preserves _ := rfl
  s₀ := 0

end Classification.PacketTable.Presentation

namespace Classification.PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N)

/-- The unshifted action only on the chosen summand inclusion. -/
def OnSummand (z : p.Word) (j : N.Occ) : Prop :=
  let c := (B.packet p.residual).toSupport j.1
  ∀ y, R.selfMap p z c ((S c).inc j.2 y) =
    B.sign x (N.matchOcc j) (p.component z) • (S c).inc j.2 y

/-- A single successful test for each occurrence in the inducing packet. -/
def Distinguished : Prop :=
  ∀ d : (B.packet p.residual).Occ, ∃ b, R.OnSummand p N S p.flipAll ⟨d,b⟩

end Classification.PacketTable.Transfers.Operators

namespace CoTempered

/-- The opposite tempered induction, its two summands and operator, and the
comparison of Corollary B.3.3 with the operator on the original induction. -/
structure AubertComparison {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (P : TwoSummands ρ) (A : ρ.IntertwiningMap ρ) where
  U : Type r
  [add : AddCommGroup U]
  [modU : Module ℂ U]
  σ : Representation ℂ G U
  Q : TwoSummands σ
  R : σ.IntertwiningMap σ
  B : V ≃ₗ[ℂ] V
  transport : AubertTransport Q P R B
  scalar : Bool → ℂ
  tempered : TemperedRelation Q R scalar
  compare : (∃ c, OrdinaryProportionality A B c) ∨
    ∃ (T : SupportDecomposition ρ B) (c : Bool → ℂ), ComponentwiseProportionality A T c

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N)

/-- Compare with the tempered operator in the reducible case. The two images
are identified inside the actual normalized induction. -/
def ComparesPairs : Prop :=
  ∀ (c : p.Class) (b b' : N.Summand c.val), b ≠ b' →
    ∃ P : TwoSummands (R.ind p c),
      (P.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
      (P.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap ∧
      Nonempty (AubertComparison P (R.selfMap p p.flipAll c))

/-- The single-inclusion criterion for words, and the reduction to one test
per inducing occurrence for the reflection at a maximal parabolic. -/
def LocalHalvingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N), (B.packet x).MultiplicityFree →
      (R.Acts p N ↔ ∀ z j, R.OnSummand p N S z j) ∧
      (p.t = 1 → B.Paired x → Function.Injective (B.packet x).pairing →
        R.Realizes p N → ComparesPairs R p N S → R.Distinguished p N S →
        ∀ j, R.OnSummand p N S p.flipAll j)

end CoTempered
end Langlands.Endoscopy
