import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamily
import Langlands.Endoscopy.CoTempered.JacquetProjection
import Langlands.Endoscopy.CoTempered.TableJacquet

/-! # Ordered embeddings and maximality on the mixed line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MixedEndpoint ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l h

namespace MixedComponentEmbedding

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    {I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d}

/-- The actual induction receiving the original inducing representation. -/
def FamilyNegative (A : MixedComponentSelect.FamilySelected I) (D : SmoothRep.{0,g,max g r} ℂ c.X.D.inducing.group.X) : Prop :=
  letI := LocalGroup.isNonarchimedean c.X.D.inducing.group
  Nonempty (JacquetProjection.Data (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (JacquetWord.applyWord I.run.N C.d (C.m-1) ((C.t-C.d)/2) (atom c.inducingClass))
    ⟨(B.P x).group,(B.packet x).label A.occ⟩ D)

/-- The corresponding induction receiving the tempered dual. -/
def FamilyPositive (A : MixedComponentSelect.FamilySelected I) (D : SmoothRep.{0,g,max g r} ℂ (B.group I.swap.occ.key).X) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.group I.swap.occ.key)
  Nonempty (JacquetProjection.Data (G := B.group I.swap.occ.key)
    ((B.packet I.swap.occ.key).label I.swap.occ.occ) (MixedTail.word I.T.spectrum C I.swap.occ)
    ⟨(B.P y).group,I.F.quotient A.j⟩ D)

end MixedComponentEmbedding

/-- The two ordered embeddings follow from projection to the specified
cuspidal data. The only vanishing input is outside the block support. -/
def MixedComponentEmbeddingFamilyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d)
    (A : MixedComponentSelect.FamilySelected I),
    (∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param I.T.L I.swap.occ →
      I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0) →
    (∀ e, C.d < e → e % 2 = C.d % 2 → I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0 ∧
      I.run.N e (atom c.inducingClass) = 0) ∧
    (∀ D, MixedComponentEmbedding.FamilyPositive A D → Occurs (G := B.group I.swap.occ.key)
      ((B.packet I.swap.occ.key).label I.swap.occ.occ) D) ∧
    ∀ D, MixedComponentEmbedding.FamilyNegative A D → Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) D

#check MixedComponentEmbeddingFamilyStatement
end Langlands.Endoscopy.CoTempered
