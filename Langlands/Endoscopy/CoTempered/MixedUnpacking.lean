import Langlands.Endoscopy.CoTempered.MixedPrefix
import Langlands.Endoscopy.CoTempered.MixedComponentSourceFamily
import Langlands.Endoscopy.CoTempered.JacquetPacking
import Langlands.Endoscopy.CoTempered.InitialTranspositions

/-! # Recovering the negative order and the common tempered factor in case (4c) -/


noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure StandardParameter ECR ECR.NegativePacking MixedStandard
open scoped Classical
open JacquetInsertion
universe u g r i o w t v k a l h y₁ z₁ f
set_option maxHeartbeats 5200000
namespace MixedUnpacking

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    {I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d}

/-- Models for transpositions, projections, extraction at a prefix, and
comparison with standard modules. The residual group and its tempered
representation are arbitrary at this stage. -/
structure Models (A : MixedComponentSelect.FamilySelected I) (b : Λ) where
  H : LocalGroup.{g}
  τ : H.Irr.{g,max g r}
  m : HalfMultisegment Λ
  smaller : S.IsStandardModule ((B.packet x).label A.occ) m τ
  D : Family.{g,max g r} c.X.D.inducing.group
  products : InitialTranspositions.Models D
  leading : ∀ i t, Nontrivial (D 0 ((i+1,i+1) :: t)) →
    Nonempty (JacquetLeading.{g,max g r,_,o,u,f,_,max g r} I.run.N c.inducingClass (C.d+2*(i+1))
      c.X.D.inducing (D 0 ((i+1,i+1) :: t)))
  projection : MixedComponentEmbedding.FamilyNegative A (D 0 (word (count C) (steps C+1)))
  allowed : ℝ → Prop
  unpack : JacquetOccurrence.Unpacking.{g,max g r,u,f,_,max g r}
    (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) I.run.N c.inducingClass
    ⟨(B.P x).group,(B.packet x).label A.occ⟩ C.d (C.m-1) (steps C) allowed
  rest : List (HalfSegment Λ)
  data : (rest : Multiset (HalfSegment Λ)) = m
  compare : Comparison.{g,max g r,max g r,y₁,z₁,l} (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) (halfLine b)
    ((((C.d : ℤ)-1 : ℤ) : ℝ)/2) allowed (front b C.d (C.m-1) (steps C)) rest
  models : ∀ u : List (HalfSegment Λ), (u : Multiset (HalfSegment Λ)) = ↑(front b C.d (C.m-1) (steps C) ++ rest) →
    (halfLine b).Ordered u → Nonempty (NegativePacking.Realizes S c.X.D.inducing.group H τ compare.C u)
  unique : ∀ (u z : HalfMultisegment Λ) (E E' : LocalGroup.{g})
    (σ : E.Irr.{g,max g r}) (σ' : E'.Irr.{g,max g r}),
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) u σ →
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) z σ' →
    u = z ∧ (⟨E,σ⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,max g r}) = ⟨E',σ'⟩

end MixedUnpacking

/-- One selected order suffices. The projection and prefix models recover
the common tempered factor and the exact removed part before the ordinary
parameter coordinates are supplied. -/
def MixedUnpackingStatement : Prop :=
  MixedReplacementStatement.{w} → MixedPrefixStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h} →
  MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h} → InitialTranspositionsStatement.{g,r} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d),
    C.CaseC → (∀ τ, JacquetOccurrence.Outside I.T C.ρ τ) →
    (∀ v, I.T.jac C.ρ (C.t+2) (I.L v) = I.L (I.T.jac C.ρ (C.t+2) v)) →
    Subsingleton (MixedComponentSelect.FamilySelected I) ∧
    ∀ (A : MixedComponentSelect.FamilySelected I) (b : Λ)
      (M : MixedUnpacking.Models.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} A b),
      (⟨M.H,M.τ⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,max g r}) = ⟨c.mark.hnt.K₀,c.mark.hnt.τ₀⟩ ∧
      c.mark.hnt.m₀ = M.m + JacquetSegments.removed b C.d (C.m-1) (steps C) ∧
      Below b C.d M.m ∧
      ∀ (φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) x.G.degree)
        (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))
        (Δ : Multiset (W × ℤ × ℕ)),
        MixedStandard.Coordinates c C b M.m c.mark.hnt.τ₀ φ ρ Δ →
        ∃ O : MixedComponentSource.FamilyOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} A b ρ,
          @MixedComponentSource.FamilyOrder.D.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁}
            V _ _ K B J Λ S R W _ ok c C dual hρ hg x y z d I A b ρ O = M.D

#check MixedUnpackingStatement
end Langlands.Endoscopy.CoTempered
