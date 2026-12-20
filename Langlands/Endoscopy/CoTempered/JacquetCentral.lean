import Langlands.Endoscopy.CoTempered.JacquetAmbient
import Langlands.Endoscopy.Classification.LocalSystem

/-! # The two central characters in the odd empty case of Lemma 7.1.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe u g r i o w t v k a l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

/-- Identification of the central induction with the one-segment model. -/
def StarPacketCase.centralModel (p : B.Presentation c.T.τ) (d : (B.packet p.residual).Occ) : Prop :=
  ∃ L : S.Induced (B.group c.T.τ) c.mark.hnt.K₀ {HalfSegment.central c.mark.ρ c.X.D.factors.a},
    Nonempty ((R.ind p ((B.packet p.residual).toSupport d)).Equiv (L.ind c.mark.hnt.τ₀))

/-- A presentation of the central induction at the tempered key of the marked
summand. The compatibility `support` concerns a possible old copy of the
inserted block in the tempered tail of the inducing member. -/
structure JacquetCentral where
  p : B.Presentation c.T.τ
  j : Fin p.t
  one : p.t = 1
  same : B.C.goodType (B.P c.T.τ).group (p.gl j)
  support : ∀ i, (B.P p.residual).block i = p.gl j →
    ∃ n, (c.X.block,n) ∈ c.X.φ₀
  d : (B.packet p.residual).Occ
  key : p.residual = c.mark.ordinary.key
  tail : HEq d c.mark.ordinary.occ
  N : p.Counts
  realizes : R.Realizes p N
  old : Function.Injective (B.packet p.residual).pairing
  full : B.PairingBijection c.T.τ
  tempered : B.TemperedSubset c.T.τ
  model : c.centralModel p d

namespace JacquetCentral
variable {c} (Z : JacquetCentral c)

/-- The marked generator of the first of the two new copies. -/
abbrev place := Z.p.places (.inr (⟨Z.j,Z.same⟩,false))

/-- A constituent over the chosen tail with prescribed central sign, and a
summand having the corresponding standard module. -/
def RealizesSign (ε : ℂ) : Prop :=
  ∃ (s : Z.N.Summand ((B.packet Z.p.residual).label Z.d)) (r : c.parts),
    B.sign c.T.τ (Z.N.matchOcc ⟨Z.d,s⟩) (e Z.place) = ε ∧
    S.HNTTempered c.mark.ρ c.X.D.factors.a c.X.D.factors.b c.mark.hnt.τ₀ (Z.N.label _ s) ∧
    S.IsStandardModule (c.N.label _ r)
      (c.mark.hnt.m₀.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b) (Z.N.label _ s)

end JacquetCentral

/-- Obtain the two distinct highly non-tempered summands from the central
induction, using uniqueness of the tempered tail at fixed positive data. -/
def JacquetCentralStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} (Z : JacquetCentral c),
    ¬Even c.X.D.b → (∀ n, (c.X.block,n) ∉ c.X.φ₀) →
    ExistenceInputs c.N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b →
    (∀ (π : (B.group c.key).Irr.{g,r}) (m : HalfMultisegment Λ)
      (τ σ : (B.group c.T.τ).Irr.{g,r}),
      S.IsStandardModule π m τ → S.IsStandardModule π m σ → τ = σ) →
    Z.RealizesSign 1 ∧ Z.RealizesSign (-1) ∧
    ∃ r r' : c.parts, r ≠ r' ∧ c.highly r ∧ c.highly r'

end Langlands.Endoscopy.CoTempered
