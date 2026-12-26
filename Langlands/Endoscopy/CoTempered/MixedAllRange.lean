import Langlands.Endoscopy.CoTempered.MixedAllFactors
import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.CoTempered.PacketCharts
import Langlands.Endoscopy.Classification.LocalFactors

/-! # Smaller packet keys and the negative singleton in case (c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllRange
open Langlands.Endoscopy.Classification Packet Parameter PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l n
set_option maxHeartbeats 2200000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}

/-- The two ordered factor keys at each representative are smaller than the
induction bound. The principal identities are at the actual twisted keys. -/
structure Below (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V)) (x : Key K) : Prop where
  lt : x.G.degree < G.degree
  ecr2 : (L.transfer K).ECR2 x
  pos : ∀ s, ((L.transfer K).choice x s).pos.key.G.degree < G.degree ∧
    (L.transfer K).ECR1 ((L.transfer K).choice x s).pos.key
  neg : ∀ s, ((L.transfer K).choice x s).neg.key.G.degree < G.degree ∧
    (L.transfer K).ECR1 ((L.transfer K).choice x s).neg.key

variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))

/-- Only the negative side at the flip needs the co-tempered assertion. -/
structure Facts (G : Index (Quadratic V)) : Prop where
  source : Below L G P.y
  target : Below L G P.x
  minus : ((L.table K).P P.x).minus (P.p.component P.p.flipAll) = {c.pres.gl c.T.j}
  cot : let z := ((L.transfer K).choice P.x (P.p.component P.p.flipAll)).neg.key
        z.G.CoTempered z.ψ

variable {P}

/-- Co-temperedness in the indexing convention of the comparison. -/
theorem Facts.atMove (F : Facts P G)
    (move : A ((L.table K).P P.y).I ≃+ A ((L.table K).P P.x).I) :
    let s := move.symm (P.p.component P.p.flipAll)
    let z := ((L.transfer K).choice P.x (move s)).neg.key
    z.G.CoTempered z.ψ := by
  dsimp only
  rw [AddEquiv.apply_symm_apply]
  exact F.cot

/-- Use the co-tempered Aubert family for the singleton. The common hypotheses
already contain surjectivity and the square identity on the source group. -/
def Facts.singleton (F : Facts P G)
    (move : A ((L.table K).P P.y).I ≃+ A ((L.table K).P P.x).I)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,n} (L.table K) G.degree)
    (common : MixedAllFactors.Conditions (L.transfer K) U.J P.y P.x move)
    (assigned : U.Assigned) (star : U.Star)
    (align : let s := move.symm (P.p.component P.p.flipAll)
             ((L.transfer K).choice P.y s).neg.key =
               (U.source _ (F.target.neg (move s)).1.le (F.atMove move)).swap.original) :
    let s := move.symm (P.p.component P.p.flipAll)
    (L.transfer K).Negative U.R U.J P.y P.x s (move s) := by
  let s := move.symm (P.p.component P.p.flipAll)
  let R := U.source _ (F.target.neg (move s)).1.le (F.atMove move)
  refine PacketTable.Transfers.Negative.ofFamily U (F.target.neg (move s)).1.le
    (F.atMove move) align (common.onto _) ?_ (L.presents K _) assigned star
  have eq : ((L.table K).P ((L.transfer K).choice P.x (move s)).neg.key).group =
      ((L.transfer K).E P.y s).split.neg.param.group := by
    refine R.swap.group_eq.symm.trans ?_
    exact congrArg ECR.Parameter.group ((congrArg (L.table K).P align.symm).trans
      ((L.transfer K).choice P.y s).neg.eq)
  rw [eq]
  exact common.negSquare s

/-- Both lower-degree packet comparisons and the twisted co-tempered singleton
follow from the original range and good type. -/
def AllRangeStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)),
    InRange G c.key → L.PacketInput G → StandardRange (L.table K) → (L.table K).DeligneTwist →
    (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j) → Facts P G

end Langlands.Endoscopy.CoTempered.MixedAllRange
