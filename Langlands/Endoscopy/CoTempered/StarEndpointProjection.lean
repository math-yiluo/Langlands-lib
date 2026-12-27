import Langlands.Endoscopy.CoTempered.StarTableEmbedding
import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Projection to an endpoint before induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient
universe t v k i g r o u

/-- A coefficient of the inducing representation invariant under the smaller
radical and covariant under the endpoint GL, with both modulus factors. -/
def TableLevi.EndpointProjection {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {H H' : B.C.G}
    {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
    (L : TableLevi B E H H' n) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    {M : Type g} [Group M] [TopologicalSpace M] (A : ParabolicModel (B.Y.group H).X M)
    {Y : Type r} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let κ := HaarModulus.closedInverseHalfCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
  let α := Langlands.twist A.half.toMonoidHom (θ.comp A.project)
  let j := fun z : GeneralLinear n E => L.equiv.symm (z,1)
  ∃ (hu : L.U ≤ A.P) (hm : ∀ z, (j z).val ∈ A.P) (p : Y →ₗ[ℂ] ρ), p ≠ 0 ∧
    (∀ (w : L.U) y, p (α ⟨w,hu w.property⟩ y) = p y) ∧
    (∀ z y, ((κ (j z) : ℂˣ) : ℂ) • p (α ⟨j z,hm z⟩ y) = ρ.representation z (p y))

/-- An endpoint coefficient on simple inducing data suffices for every
nonzero map into that induction. -/
def StarEndpointProjectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)
      (π : SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X)
      (ρ : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
      {M : Type g} [Group M] [TopologicalSpace M] (A : ParabolicModel (B.Y.group H).X M)
      {Y : Type (max g r)} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y),
    letI := LocalGroup.isNonarchimedean (B.Y.group H)
    IsUnimodularModulus L.U L.closed → (jacquet L π).HasFiniteLength →
    IsAdmissible (jacquet L π).representation → ρ.IsIrreducible → IsAdmissible ρ.representation →
    θ.IsIrreducible → L.EndpointProjection ρ A θ →
    (∃ f : π.representation.IntertwiningMap (A.ind θ), f ≠ 0) →
    ∃ (τ : SmoothRep.{0,g,max g r} ℂ (B.Y.group H').X)
      (f : π.representation.IntertwiningMap (L.induceTensor ρ τ).representation),
      τ.IsIrreducible ∧ IsAdmissible τ.representation ∧ f ≠ 0

end Langlands.Endoscopy.CoTempered
