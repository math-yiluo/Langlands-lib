import Langlands.Endoscopy.Classification.OrderedPacketSigns
import Langlands.Endoscopy.Classification.EndoscopicOrientedSignsProof
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Outer.OddFactorsProof

/-! # Rank bounds and relabelling for the ordered packet signs -/

namespace Langlands.Endoscopy
open Finset
open scoped Classical

private theorem mem_target {P Q : Type} (R : LeviSubdivision.Rows.{0,0,0} P Q)
    (p : P) (j : Q) (w : R.Weyl p) :
    w ∈ univ.filter (fun v => R.target p v = j) ↔ R.target p w = j := by
  simp

theorem LeviSubdivision.Rows.Relabel.signs {P Q R P' Q' R' : Type}
    [Fintype P] [Fintype P']
    {Y : LeviSubdivision.Rows.{0,0,0} P (Q × R)}
    {Z : LeviSubdivision.Rows.{0,0,0} P' (Q' × R')}
    (e : Y.Relabel Z) (hz : Z.Signs) : Y.Signs := by
  intro j
  rw [e.endoscopic j, ← hz]
  apply Fintype.sum_equiv e.source
  intro p
  rw [e.ambient p]
  congr 2
  apply card_bij' (fun w _ => e.weyl p w) (fun w _ => (e.weyl p).symm w)
  · intro w hw
    exact (mem_target _ _ _ _).mpr ((e.target p w).symm.trans
      (congrArg (e.pos.prodCongr e.neg) ((mem_target _ _ _ _).mp hw)))
  · intro w hw
    refine (mem_target _ _ _ _).mpr ((e.pos.prodCongr e.neg).injective ?_)
    rw [e.target, Equiv.apply_symm_apply]
    exact (mem_target _ _ _ _).mp hw
  · exact fun w _ => (e.weyl p).symm_apply_apply w
  · exact fun w _ => (e.weyl p).apply_symm_apply w

namespace Classification
open Packet EndoscopicWeyl.Oriented
universe u v w i g r o a

private theorem rank_le (G : Index Q) : G.rowRank false ≤ G.degree / 2 := by
  cases G with
  | evenO n η _ => cases η <;> simp [Index.rowRank, Index.degree]
  | _ => exact le_rfl

variable {W : Type u} [Group W] [TopologicalSpace W]

private theorem inner_signs (n p m : ℕ) (η ηp ηm : Option (Quadratic W))
    (h : n = 0 → η = none) (hp : p = 0 → ηp = none) (hm : m = 0 → ηm = none)
    (hs : p + m = n) (hd : discriminant η = discriminant ηp * discriminant ηm) :
    let G := Index.evenO n η h
    let P := Index.evenO p ηp hp
    let M := Index.evenO m ηm hm
    (rows (G.rowD false) (P.rowD false) (M.rowD false)
      (G.rowRank false) (P.rowRank false) (M.rowRank false)).Signs := by
  dsimp only
  have hp' : ηp ≠ none → p ≠ 0 := fun hh h0 => hh (hp h0)
  have hm' : ηm ≠ none → m ≠ 0 := fun hh h0 => hh (hm h0)
  have hval (w : W) := DFunLike.congr_fun hd ((w, 1), 1)
  cases η <;> cases ηp <;> cases ηm
  · apply signStatement <;> simp [Index.rowD, Index.rowRank, hs]
  · rename_i q
    obtain ⟨w, hw⟩ := q.property.2.1
    have he : (1 : ℂˣ) = 1 * q.val w := hval w
    exact False.elim (hw ((one_mul _).symm.trans he.symm))
  · rename_i q
    obtain ⟨w, hw⟩ := q.property.2.1
    have he : (1 : ℂˣ) = q.val w * 1 := hval w
    exact False.elim (hw ((mul_one _).symm.trans he.symm))
  · specialize hp' (by simp)
    specialize hm' (by simp)
    apply signStatement <;> simp [Index.rowD, Index.rowRank] <;> omega
  · rename_i q
    obtain ⟨w, hw⟩ := q.property.2.1
    have he : q.val w = 1 * 1 := hval w
    exact False.elim (hw (he.trans (one_mul _)))
  · specialize hm' (by simp)
    apply signStatement <;> simp [Index.rowD, Index.rowRank]
    omega
  · specialize hp' (by simp)
    apply signStatement <;> simp [Index.rowD, Index.rowRank]
    omega
  · specialize hp' (by simp)
    apply signStatement <;> simp [Index.rowD, Index.rowRank]
    omega

private theorem packet_signs {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)
    (h : D.InnerDiscriminants x s) : (D.packetRows x s).Signs := by
  have hs := ((localFactors B).2.2 D x s).1
  have hp := rank_le (D.choice x s).pos.key.G
  have hm := rank_le (D.choice x s).neg.key.G
  have upper : (D.choice x s).pos.key.G.rowRank false +
      (D.choice x s).neg.key.G.rowRank false ≤ x.G.degree / 2 := by omega
  unfold PacketTable.Transfers.packetRows
  dsimp only
  cases hg : x.G with
  | evenO n η hη =>
    rw [hg, Index.degree] at hs
    by_cases he : s ∈ (B.P x).family.plus
    · obtain ⟨p, ηp, hηp, m, ηm, hηm, h₁, h₂, hd⟩ := h he n η hη hg
      rw [h₁, h₂, Index.degree, Index.degree] at hs
      have hx : decide (s ∉ (B.P x).family.plus) = false := by simp [he]
      rw [hx, h₁, h₂]
      exact inner_signs n p m η ηp ηm hη hηp hηm (by omega) hd
    · have ht : Generic.TwistDimensions B.C := fun χ hc _ b =>
        ⟨B.twist_dim χ hc b, B.twist_arthur χ hc b⟩
      have ho : (D.choice x s).neg.key.G.degree % 2 = 1 := by
        rw [← B.degree, (D.choice x s).neg.eq, Generic.factor_dimension ht,
          ← Nat.odd_iff, ← ZMod.natCast_ne_zero_iff_odd, Outer.minus_dimension_cast]
        exact he
      have hx : decide (s ∉ (B.P x).family.plus) = true := by simp [he]
      have hh : (D.choice x s).pos.key.G.rowRank false +
          (D.choice x s).neg.key.G.rowRank false ≤ n - 1 := by omega
      rw [hx]
      cases η <;> exact signStatement _ _ _ _ _ _ hh (by simp [Index.rowD])
  | oddSO n | sp n | unitary _ n =>
    rw [hg] at upper
    exact signStatement _ _ _ _ _ _ upper (by simp [Index.rowD])

theorem orderedPacketSigns : OrderedPacketSignsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x s h
  have hs := packet_signs D x s h
  exact ⟨hs, fun _ e => e.signs hs⟩

end Classification
end Langlands.Endoscopy
