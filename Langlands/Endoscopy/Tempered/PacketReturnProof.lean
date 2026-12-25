import Langlands.Endoscopy.Tempered.PacketReturnStatement
import Langlands.Endoscopy.Tempered.InducedLabelsProof
import Langlands.Endoscopy.Classification.SummandTrace

/-! # Proof of agreement of constituent labels and the all-test formula -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open PacketTable.Transfers.Operators
open scoped Classical

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {x : Key K} {p q : B.Presentation x}
    {N : p.Counts} {M : q.Counts} {ℓ μ : (B.packet x).Occ → AddChar (B.P x).family.Full ℂ}

private theorem identify_gen {y : Key K} (e : y = x) (j : (B.packet y).Occ)
    (k : (B.P x).I) (i : (B.P y).I) (hk : (B.P x).block k = (B.P y).block i) :
    (B.packet x).pairing (identify B e j) ((B.P x).family.gen k) =
      (B.packet y).pairing j ((B.P y).family.gen i) := by
  subst y
  exact congrArg ((B.packet x).pairing j) ((B.P x).family.gen_eq hk)

private theorem empty_eq (h : p.t = 0)
    (he : ∀ j : N.Occ, N.matchOcc j = identify B (p.empty h) j.1)
    (hp : Labels R p N ℓ) : ℓ = (B.packet x).pairing := by
  funext i
  obtain ⟨j, rfl⟩ := N.matchOcc.surjective i
  apply (B.P x).family.addChar_ext
  intro k
  obtain ⟨s, rfl⟩ := p.places.surjective k
  rcases s with s | ⟨b,d⟩
  · have hs := (hp j).1 ((B.P p.residual).family.gen s)
    rw [p.blockInclusion.inclusion_gen] at hs
    refine hs.trans ?_
    rw [he j]
    exact (identify_gen (p.empty h) j.1 _ s (p.keeps s)).symm
  · exact (Nat.not_lt_zero b.val.val (lt_of_lt_of_eq b.val.isLt h)).elim

private theorem same_value {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {v : V} {F : V →ₗ[ℂ] U} {a b : ℂ}
    {T : Module.End ℂ V} {T' : Module.End ℂ U}
    (hf : ∀ z, F (T z) = T' (F z)) (h : F v ≠ 0)
    (hv : T v = a • v) (hv' : T' (F v) = b • F v) : a = b := by
  exact smul_left_injective ℂ h
    ((map_smul F a v).symm.trans ((congrArg F hv.symm).trans ((hf v).trans hv')))

set_option maxHeartbeats 1600000 in
private theorem compare_eq (S : R.Splitting p N) (C : Compare R p q N M S)
    (hp : Labels R p N ℓ) (hq : Labels R q M μ) : ℓ = μ := by
  funext i
  obtain ⟨j, rfl⟩ := N.matchOcc.surjective i
  apply (B.P x).family.addChar_ext
  intro k
  let l := M.matchOcc.symm (N.matchOcc j)
  let c := (B.packet p.residual).toSupport j.1
  let d := (B.packet q.residual).toSupport l.1
  have hmatch : M.matchOcc l = N.matchOcc j := M.matchOcc.apply_symm_apply _
  have he : N.label c.val j.2 = M.label d.val l.2 :=
    (N.preserves j).symm.trans ((congrArg (B.packet x).label hmatch.symm).trans (M.preserves l))
  obtain ⟨m,n,F,hm,hn,hF,y,hy⟩ := C j k
  have hq' : ∀ ι : ((B.group x).model (N.label c.val j.2)).representation.IntertwiningMap (R.ind q d),
      ∀ z, R.pairedOp q d n (ι z) = μ (M.matchOcc l) (q.componentHom n).toAdd • ι z := by
    rw [he]
    exact (hq l).2 n
  have hval := same_value (F := F.toLinearMap) (v := (S c).inc j.2 y)
    (T := R.pairedOp p c m) (T' := R.pairedOp q d n) hF hy
    ((hp j).2 m ((S c).inc j.2) y) (hq' (F.comp ((S c).inc j.2)) y)
  rw [hmatch, hm, hn] at hval
  exact hval

set_option maxHeartbeats 1500000 in
private theorem realizes (S : R.Splitting p N) (hp : Labels R p N (B.packet x).pairing) :
    R.Realizes p N ∧ R.Acts p N := by
  refine ⟨⟨⟨S⟩, ?_⟩, ?_⟩
  · intro j s
    exact (hp j).1 ((B.P p.residual).family.centralRelations.mkQ s)
  · intro u j c ι y
    have hv := (hp j).2 (p.word u) ι y
    exact hv.trans (congrArg (fun a => (B.packet x).pairing (N.matchOcc j)
      (Multiplicative.toAdd a) • ι y) (p.componentHom_word u))

set_option maxHeartbeats 1000000 in
private theorem value_eq (S : R.Splitting p N) (hp : R.Acts p N) (z : p.Word)
    (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f = R.value p z f := by
  let d : ℂ := (B.C.kind (B.P x).group).index
  have hd : d ≠ 0 := by
    unfold d
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  apply mul_left_cancel₀ hd
  have he : d * B.S.distribution (B.P x) (B.packet x) (p.component z + (B.P x).sArthur) f =
      wordCharacter p z f := (B.S.distribution_shift (B.packet x) (p.component z) f).trans
        (wordCharacter_apply p z f).symm
  rw [he, ← R.traceSum_eq_of_acts p N S hp z f, value]
  change _ = d * (d⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, traceSum]
  refine Finset.sum_congr rfl ?_
  intro j _
  let c := (B.packet p.residual).toSupport j
  let A := Character.finiteRankIntegratedAction (B.group x).haar (R.ind p c) (R.adm p c) f
  let T := (R.selfMap p z c).toLinearMap
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange A.val A.property T).trans
    (BaseChange.twistedDistribution_apply (B.group x).haar (R.ind p c) (R.adm p c) T f).symm

end InducedLabels

open InducedLabels in
set_option maxHeartbeats 1500000 in
theorem packetReturn : PacketReturnStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x q A
  have key (p : B.Presentation x) := inducedLabels R p (A.counts p) (A.free p) (A.split p) (A.laws p)
  obtain ⟨ℓ, hq, uniq⟩ := key q
  have ht (p : B.Presentation x) (h : 0 < p.t) : Labels R p (A.counts p) ℓ := by
    obtain ⟨μ, hp, _⟩ := key p
    exact compare_eq (A.split p) (A.compare p h) hp hq ▸ hp
  refine ⟨ℓ, ⟨hq, ht, fun h => empty_eq h (A.empty q h) hq, ?_⟩, fun μ hμ => uniq μ hμ.1⟩
  intro hℓ
  have hp (p : B.Presentation x) : Labels R p (A.counts p) (B.packet x).pairing := by
    rcases Nat.eq_zero_or_pos p.t with h | h
    · obtain ⟨μ, hμ, _⟩ := key p
      exact empty_eq h (A.empty p h) hμ ▸ hμ
    · exact hℓ ▸ ht p h
  have hs (p : B.Presentation x) := realizes (A.split p) (hp p)
  have hc : R.Compatible x := fun p => ⟨A.counts p, (hs p).1⟩
  have hv (p : B.Presentation x) := value_eq (A.split p) (hs p).2
  refine ⟨hs, hc, hv, fun hm => ⟨hc, ?_⟩⟩
  intro p z f s
  exact ⟨hv p z f, hm p z f⟩

end Langlands.Endoscopy.Tempered
