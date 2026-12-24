import Langlands.Endoscopy.CoTempered.MixedComponentEmbeddingFamily
import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.CoTempered.MixedMember
import Langlands.Endoscopy.CoTempered.JacquetRank
import Langlands.Endoscopy.CoTempered.StarPacketC

/-! # Choosing the inducing representation for the smaller mixed presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure StandardParameter ECR ECR.NegativePacking MixedStandard
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁
namespace MixedComponentSource

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    {I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d}

/-- The standard data attached to a selected occurrence, the first-exponent
Jacquet test, and comparison data for sorting the negative segments. -/
structure FamilyOrder (A : MixedComponentSelect.FamilySelected I) (b : Λ)
    (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j)) where
  φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) x.G.degree
  m : HalfMultisegment Λ
  τ : c.mark.hnt.K₀.Irr.{g,max g r}
  Δ : Multiset (W × ℤ × ℕ)
  coord : MixedStandard.Coordinates c C b m τ φ ρ Δ
  smaller : S.IsStandardModule ((B.packet x).label A.occ) m τ
  D : Family.{g,max g r} c.X.D.inducing.group
  exchange : Transpositions D
  first : ∀ j l, Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) (D 0 ((j+1,j+1) :: l)) →
    I.run.N (C.d+2*(j+1)) (atom c.inducingClass) ≠ 0
  projection : MixedComponentEmbedding.FamilyNegative A (D 0 (word (count C) (steps C+1)))
  allowed : ℝ → Prop
  stop : Residual (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) (steps C) (count C) allowed
  removed : List (HalfSegment Λ)
  rest : List (HalfSegment Λ)
  factors : (removed : Multiset (HalfSegment Λ)) = negativeSegments (seg C b) (steps C) (count C)
  tail : (rest : Multiset (HalfSegment Λ)) = m
  comp : Comparison.{g,max g r,max g r,y₁,z₁,l} (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (D (negativeSegments id (steps C) (count C)) []) (halfLine b)
    ((((C.d : ℤ) - 1 : ℤ) : ℝ) / 2) allowed removed rest
  models : ∀ l : List (HalfSegment Λ), (l : Multiset (HalfSegment Λ)) = ↑(removed ++ rest) →
    (halfLine b).Ordered l → Nonempty (NegativePacking.Realizes S c.X.D.inducing.group c.mark.hnt.K₀ τ comp.C l)
  unique : ∀ (m₁ m₂ : HalfMultisegment Λ) (τ₁ τ₂ : c.mark.hnt.K₀.Irr.{g,max g r}),
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) m₁ τ₁ →
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) m₂ τ₂ → m₁ = m₂ ∧ τ₁ = τ₂

end MixedComponentSource

set_option maxHeartbeats 1400000 in
/-- The two strictly smaller packets and the negative Jacquet test supply
an inducing occurrence with the data required for the marked summand. -/
def MixedComponentSourceFamilyStatement : Prop :=
  LocalIndependenceStatement.{t,v,k,i,g,max g r,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC → L.PacketInput c.key.G →
    StandardRange (L.table K) → BlockTraceCatalog (L.table K) →
    ∀ {names : MixedKeys.Names c} {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
      (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)) (N : P.p.Counts),
    (L.ops K).Realizes P.p N → ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b →
    ∀ (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) P.p.residual.G.degree),
    (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
      Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
        (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
    ∀ (b : Λ), (S.deg b).val = c.X.dim C.ρ →
    ∀ (ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim j))
      {z d : Key K} (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
        P.p.residual P.q.residual z d),
    d.G = P.q.residual.G → (L.table K).TemperedMembers d →
    (∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param I.T.L I.swap.occ →
      I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0) →
    (∀ A : MixedComponentSelect.FamilySelected I, Nonempty (MixedComponentSource.FamilyOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} A b ρ)) →
    ∃ (A : MixedComponentSelect.FamilySelected I) (J : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
      c C P.p N A.occ), J.dim = c.X.dim ∧ HEq J.ρ ρ ∧ J.ψ = ψ

#check MixedComponentSourceFamilyStatement
end Langlands.Endoscopy.CoTempered
