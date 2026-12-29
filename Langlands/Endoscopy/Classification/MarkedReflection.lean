import Langlands.Endoscopy.Classification.MarkedPair
import Langlands.Endoscopy.Tempered.GeneratorWords

/-! # The split comparison as a weighted trace of one reflection -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection HarmonicAnalysis CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- The reflection is fixed as the retained representative varies. Only
the signs of the residual occurrences depend on that representative. -/
def reflectionTrace (R : D.Operators) (p : B.Presentation x)
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I) :
    Distribution (B.group x).X :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    ∑ k : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport k
      B.sign p.residual k (t + (B.P p.residual).sArthur) •
        BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
          (R.pairedOp p c (p.reflGen j.val))

theorem Models.split_action {M : R.ActionAt p} (h : R.Models p M)
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I)
    (k : (B.packet p.residual).Occ) :
    (M.act k ((B.P x).family.centralRelations.mkQ (p.splitPair j t + (B.P x).sArthur))).toLinearMap =
      B.sign p.residual k (t + (B.P p.residual).sArthur) •
        R.pairedOp p ((B.packet p.residual).toSupport k) (p.reflGen j.val) := by
  let q := (B.P x).family.centralRelations.mkQ
  have shift : q (pad p.keep (B.P p.residual).sArthur) = q (B.P x).sArthur :=
    (p.proper (Nat.zero_lt_of_lt j.val.isLt)).alignment.shift
  have he : q (p.splitPair j t + (B.P x).sArthur) =
      q (pad p.keep (t + (B.P p.residual).sArthur)) + q (p.component (p.reflectionLetter j)) := by
    rw [Presentation.splitPair,p.reflectionLetter_component,map_add,map_add,map_add,map_add,shift]
    exact add_right_comm _ _ _
  have hw : p.word (p.reflectionLetter j) = p.reflGen j.val :=
    Prod.ext (congrArg Multiplicative.ofAdd (map_zero _)) rfl
  rw [he,← hw,← selfMap_eq_pairedOp,← h k (p.reflectionLetter j)]
  apply LinearMap.ext
  intro v
  exact (M.add k _ _ v).trans (M.residual k _ _)

theorem Models.split_value {M : R.ActionAt p} (h : R.Models p M)
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I)
    (f : B.S.Test (B.P x).group) :
    R.markedValue p (p.splitPair j t) f = R.reflectionTrace p j t f := by
  rw [h.markedValue]
  unfold ComponentAction.value reflectionTrace
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [h.split_action,BaseChange.twistedDistribution_smul,LinearMap.smul_apply,smul_eq_mul]

/-- Compare the reflection with two principal GL preimages on the actual
ordered pair of factors of the split representative. -/
def ReflectionComparison (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ j t, let s := p.splitPair j t
    ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
    ∀ b c, let P := (D.choice x s).pos
           let N := (D.choice x s).neg
           (D.L P.key).matching (D.L P.key).principal b (P.atKey rfl h.1) →
           (D.L N.key).matching (D.L N.key).principal c (N.atKey rfl h.2) →
           (D.L P.key).extendedTheta b * (D.L N.key).extendedTheta c = R.reflectionTrace p j t f

theorem ReflectionComparison.pair (h : R.ReflectionComparison p)
    (lower : ∀ y : Key K, y.G.Smaller x.G → D.ECR1 y)
    {M : R.ActionAt p} (hm : R.Models p M) (d : M.Marking)
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (t : A (B.P p.residual).I) :
    D.PairAt x d.packet (p.splitPair j t) := by
  let s := p.splitPair j t
  let P := (D.choice x s).pos
  let N := (D.choice x s).neg
  obtain ⟨hp,hn⟩ := p.splitPair_smaller D j t
  rintro f ⟨hf,k,hk,⟨b,hb⟩,⟨c,hc⟩⟩
  have ep := (D.stableAt P.key P.eq (lower _ hp)).ecr b k.1 hb
  have en := (D.stableAt N.key N.eq (lower _ hn)).ecr c k.2 hc
  refine ⟨k,hk,?_⟩
  rw [d.distribution,← hm.markedValue,hm.split_value]
  exact (congrArg₂ (· * ·) ep.symm en.symm).trans (h j t f hf k hk b c hb hc)

theorem ReflectionComparison.all (h : R.ReflectionComparison p) (one : p.t = 1)
    {M : R.ActionAt p} (hm : R.Models p M) (d : M.Marking)
    (hd : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0)
    (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
    (geo : ∀ s, p.OrientedPair s → ∃ Y : D.OrderedCuts x s, Geometry Y ∧ Y.KernelRows)
    (ex : ∀ s, ¬ p.OrientedPair s → D.Exchanges x s (s + z _))
    (padded : ∀ t, D.PairAt x d.packet (pad p.keep t)) : ∀ s, D.PairAt x d.packet s :=
  pairAt_of_one one d.packet hd first geo ex padded fun j t _ _ =>
    h.pair (fun y hy => first y (Nat.le_of_lt hy)) hm d j t

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
