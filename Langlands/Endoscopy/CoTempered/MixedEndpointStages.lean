import Langlands.Endoscopy.CoTempered.StarEndpointProjection
import Langlands.Representation.Induction.BinaryProductTensor
import Langlands.Representation.Induction.SmoothSplitStages

/-! # Removing a linear endpoint inside a normalized induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open Induction Induction.BinaryTensor
open scoped TensorProduct
universe t v k i g r o u
set_option maxHeartbeats 2400000
namespace MixedEndpointStages
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H J M : B.C.G} {n m : ℕ} (P : TableLevi B E H J n) (Q : TableLevi B E J M m)
    (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear m E))
    {N : Type g} [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (N × (B.Y.group M).X))
    {Z : Type (r)} [AddCommGroup Z] [Module ℂ Z] (θ : Representation ℂ N Z)

/-- The linear endpoint map on the common refinement. Its identity has
both half moduli and is independent of the residual representation. -/
def Projection : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  letI := LocalGroup.isNonarchimedean (B.Y.group J)
  let p := P.equiv.toMonoidHom.comp P.decomp.projection
  let U := (⊤ : Subgroup (GeneralLinear n E)).prod Q.P
  let δ := inductionCharacter P.U P.P P.closed P.decomp.le_normalizer
  let ε := inductionCharacter Q.U Q.P Q.closed Q.decomp.le_normalizer
  ∃ (R : Subgroup (B.Y.group H).X) (hp : R ≤ P.P) (ha : R ≤ A.P)
    (hr : ∀ z : P.P, (z : (B.Y.group H).X) ∈ R ↔ p z ∈ U)
    (χ : SmoothCharacter ℂ (GeneralLinear n E × (B.Y.group J).X)),
    (∀ z, χ.toMonoidHom (p z) = δ.toMonoidHom z) ∧
    let a := Subgroup.inclusion ha
    let b := splitStagesProjection hp p hr
    let c := fun z : R => ((⊤ : Subgroup (GeneralLinear n E)).prodEquiv Q.P (b z)).2
    let q := fun z => Q.equiv (Q.decomp.projection (c z))
    (∀ z, (A.project (a z)).2 = (q z).2) ∧
    ∃ f : Z →ₗ[ℂ] ρ ⊗[ℂ] Y, f ≠ 0 ∧ ∀ z v,
      f (((A.half.toMonoidHom (a z) : ℂˣ) : ℂ) • θ (A.project (a z)).1 v) =
        ((χ.toMonoidHom (b z) : ℂˣ) : ℂ) • ((ε.toMonoidHom (c z) : ℂˣ) : ℂ) •
          external ρ.representation Y.representation ((b z).val.1,(q z).1) (f v)
end MixedEndpointStages

/-- A nonzero coefficient on the linear factor yields the iterated induction
map for every smooth input mapping nontrivially into the full induction. -/
def MixedEndpointStagesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {H J M : B.C.G} {n m : ℕ} (P : TableLevi B E H J n) (Q : TableLevi B E J M m)
    (ρ : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E))
    (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E))
    {N : Type g} [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (N × (B.Y.group M).X))
    {Z : Type (max g u r)} [AddCommGroup Z] [Module ℂ Z] (θ : Representation ℂ N Z),
    Continuous P.decomp.projection → CompactSpace (LeftQuotient Q.P) →
    MixedEndpointStages.Projection P Q ρ Y A θ →
    ∀ (τ : SmoothRep.{0,g,max g u r} ℂ (B.Y.group M).X)
      (π : SmoothRep.{0,g,max g u r} ℂ (B.Y.group H).X),
    τ.IsIrreducible → (external θ τ.representation).IsIrreducible →
    (∃ f : π.representation.IntertwiningMap (A.ind (external θ τ.representation)), f ≠ 0) →
    ∃ h : π.representation.IntertwiningMap
      (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} P ρ
        (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} Q Y τ)).representation, h ≠ 0

#check MixedEndpointStagesStatement
end Langlands.Endoscopy.CoTempered
