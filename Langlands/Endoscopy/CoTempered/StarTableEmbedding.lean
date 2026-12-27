import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Endoscopy.CoTempered.StarMiddleSeries

/-! # Positive Jacquet multiplicities from induction with a general residual factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear MixedProductTensor
open StarTableQuotient
universe t v k i g r o u

/-- Induce the tensor with an arbitrary smooth residual factor along the
specified table Levi. -/
def TableLevi.induceTensor {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {H H' : B.C.G} {n : ℕ}
    (L : TableLevi B E H H' n) (ρ : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (τ : SmoothRep.{0,g,max g r} ℂ (B.Y.group H').X) :
    SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  (normalizedInductionFunctor L.decomp L.closed).obj ((L.tensorLeft ρ).obj τ)

/-- A map into an induction detects a positive entry of the Jacquet table
at the inducing linear representation, with no simplicity required of the
residual inducing representation. -/
def StarTableEmbeddingStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)
      (π : SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X)
      (ρ : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
      (τ : SmoothRep.{0,g,max g r} ℂ (B.Y.group H').X),
    letI := LocalGroup.isNonarchimedean (B.Y.group H)
    IsUnimodularModulus L.U L.closed → (jacquet L π).HasFiniteLength →
    IsAdmissible (jacquet L π).representation → ρ.IsIrreducible → IsAdmissible ρ.representation →
    (∃ f : π.representation.IntertwiningMap (L.induceTensor ρ τ).representation, f ≠ 0) →
    ∃ b : B.S.Irr H', ∀ m, L.Multiplicity π ρ ((B.Y.group H').model b) m → 0 < m

end Langlands.Endoscopy.CoTempered
