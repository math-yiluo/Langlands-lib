import Langlands.Endoscopy.CoTempered.StarBoundedInputs
import Langlands.Endoscopy.CoTempered.StarBoundedProof
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Restriction of character identities and packet hypotheses -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u v w i g r o a

namespace StarBounded
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {N : ℕ} {x : Key K}

/-- Reindex the sum without altering the component, the labels, the pairings or the test. -/
theorem distribution (B : PacketTable.{u,v,w,i,g,r,o} K) (hx : x.G.degree ≤ N)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) ((table B N).packet x) s f =
      B.S.distribution (B.P x) (B.packet x) s f := by
  unfold ECR.Spectrum.distribution
  congr 1
  exact (Fintype.sum_equiv (occ B hx) _ _ (fun _ => rfl))

/-- Reindex the connected distribution after transporting to the factor parameter. -/
theorem connected (B : PacketTable.{u,v,w,i,g,r,o} K) (hx : x.G.degree ≤ N)
    {P : ECR.Parameter.{u,v,w,i} B.C} (e : B.P x = P) (f : B.S.ConnectedTest P.group) :
    B.S.connectedValue P (e ▸ (table B N).packet x) f =
      B.S.connectedValue P (e ▸ B.packet x) f := by
  subst P
  exact distribution B hx 0 f.val

variable (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)

/-- Both ordered factors lie in range by additivity of their degrees. -/
theorem endoscopic (hx : x.G.degree ≤ N) (s : A (B.P x).I) (h : (D.E x s).Tests) :
    ((transfer N D).E x s).value h = (D.E x s).value h := by
  have hd := ((localFactors B).2.2 D x s).1
  have hp : (D.choice x s).pos.key.G.degree ≤ N :=
    (Nat.le_add_right _ _).trans (hd.le.trans hx)
  have hn : (D.choice x s).neg.key.G.degree ≤ N :=
    (Nat.le_add_left _ _).trans (hd.le.trans hx)
  exact congrArg₂ (· * ·) (connected B hp (D.choice x s).pos.eq h.1)
    (connected B hn (D.choice x s).neg.eq h.2)

variable {D} (R : D.Operators)

/-- Reindex the operator trace, preserving every repeated inducing label. -/
theorem value (p : (table B N).Presentation x) (hx : x.G.degree ≤ N) (z : p.Word)
    (f : B.S.Test (B.P x).group) :
    (operators N D R).value p z f = R.value (presentation B N x p) (word p z) f := by
  unfold PacketTable.Transfers.Operators.value
  congr 1
  exact (Fintype.sum_equiv (occ B (residual_le p hx)) _ _ (fun _ => rfl))

set_option maxHeartbeats 1000000 in
theorem alir (hx : x.G.degree ≤ N) (h : R.ALIR x) : (operators N D R).ALIR x := by
  constructor
  · intro p
    obtain ⟨C,hC⟩ := h.1 (presentation B N x p)
    exact ⟨restrictCounts p hx C, restrictRealizes p hx R C hC⟩
  intro p z f
  let s := p.component z + ((table B N).P x).sArthur
  have h' := h.2 (presentation B N x p) (word p z) f
  exact ⟨(distribution B hx s f).trans (h'.1.trans (value R p hx z f).symm),
    fun hf k hk => (endoscopic D hx s k).trans ((h'.2 hf k hk).trans (value R p hx z f).symm)⟩

theorem tempered (_hx : x.G.degree ≤ N) (h : B.TemperedSubset x) :
    (table B N).TemperedSubset x := by
  obtain ⟨ht, hb, χ, hχ⟩ := h
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rintro c ⟨j,hj⟩
    exact ht c ⟨j.val,hj⟩
  · intro j k he
    have hv := congrArg Subtype.val he
    exact Subtype.ext (hb.1 (a₁ := j.val) (a₂ := k.val) (Subtype.ext hv))
  · rintro ⟨c,j,hj⟩
    exact ⟨j,Subtype.ext hj⟩
  · refine ⟨fun c => χ ⟨c.val, ?_⟩, fun j => hχ j.val⟩
    obtain ⟨j,hj⟩ := c.property
    exact ⟨j.val,hj⟩

variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)} {ψ : G.Param}

theorem character (hG : G.degree ≤ N) (h : L.Character G ψ) : (cut N L).Character G ψ := by
  let x := G.key ψ
  let B := L.table G.extension
  have hx : x.G.degree ≤ N := hG
  refine ⟨⟨h.1.1,fun j s => h.1.2 j.val s⟩, ?_, ?_⟩
  · intro f k hfk
    exact (h.2.1 f k hfk).trans (distribution B hx 0 k.val).symm
  · intro s f hf k hk
    exact (endoscopic (L.transfer _) hx s k).trans
      ((h.2.2 s f hf k hk).trans (distribution B hx s f).symm)

theorem relations (hG : G.degree ≤ N) (h : L.Relations G ψ) : (cut N L).Relations G ψ :=
  ⟨character L hG h.1, alir (L.ops G.extension) (x := G.key ψ) hG h.2⟩

end StarBounded

theorem starBoundedInputs : StarBoundedInputsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L G N hG
  constructor
  · intro h
    exact ⟨fun ψ hψ => StarBounded.relations L hG (h.1 ψ hψ),
      fun H hH ψ => StarBounded.relations L (hH.le.trans hG) (h.2 H hH ψ)⟩
  · intro h H hH φ ht
    obtain ⟨hc,hb⟩ := h H hH φ ht
    exact ⟨StarBounded.character L (hH.trans hG) hc,
      StarBounded.tempered (x := H.key φ) (hH.trans hG) hb⟩

end Langlands.Endoscopy.CoTempered
