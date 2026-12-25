import Langlands.Endoscopy.CoTempered.StarSpectral
import Langlands.Endoscopy.Generic.DescentProof

/-! # Separation by positivity on finite character spans -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StarSpectral
open scoped Classical
universe u v w i g r o a

namespace StarSpectral
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}

/-- ECR1 at a key with tempered blocks: the ordinary rows sum to the twisted row
times the index `[G : G°]`. -/
private theorem row_sum (x : Key K) (h : D.ECR1 x) (ht : Generic.TemperedBlocks (B.P x)) :
    (∑ j : (B.packet x).Occ, vec D x (some j)) =
      (↑(B.C.kind (B.P x).group).index : ℂ) • vec D x none := by
  apply Subtype.ext
  funext p
  have hn : (↑(B.C.kind (B.P x).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, vec, row, smul_eq_mul]
  rw [h _ _ p.property, ECR.Spectrum.connectedValue, ECR.Spectrum.distribution,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ht.sArthur_eq_zero]
  simp

/-- Under the comparison and ECR1 at both keys, no group and irreducible class
occurs at both keys. -/
private theorem disjoint {x y : Key K} (hc : Comparison D x y)
    (hx : D.ECR1 x) (hy : D.ECR1 y) (tx : Generic.TemperedBlocks (B.P x))
    (ty : Generic.TemperedBlocks (B.P y)) (j : (B.packet x).Occ) (k : (B.packet y).Occ) :
    (⟨(B.P x).group, (B.packet x).label j⟩ : TableIrr B) ≠
      ⟨(B.P y).group, (B.packet y).label k⟩ := by
  intro he
  obtain ⟨F,hF,hn,hp⟩ := hc
  have hz : F (∑ i : (B.packet x).Occ, vec D x (some i))
      (∑ l : (B.packet y).Occ, vec D y (some l)) = 0 := by
    rw [row_sum x hx tx, row_sum y hy ty, map_smul, map_smulₛₗ, LinearMap.smul_apply, hF,
      smul_zero, smul_zero]
  have hr := congrArg Complex.re hz
  simp only [map_sum, LinearMap.sum_apply, Complex.re_sum, Complex.zero_re] at hr
  apply (ne_of_gt _) hr
  rw [Finset.sum_comm]
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun l _ => hn i l)
  exact ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun l _ => hn j l) ⟨k,Finset.mem_univ _,hp j k he⟩⟩

/-- The tempered input gives ECR1 and injective labels at a tempered key in range. -/
private theorem atKey (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)}
    (ht : L.TemperedInput G) (x : Key K) (hx : x.G.degree ≤ G.degree)
    (tx : x.G.Tempered x.ψ) : (L.transfer K).ECR1 x ∧
      Function.Injective ((L.table K).packet x).label := by
  obtain ⟨H,rfl,φ⟩ := x
  obtain ⟨h,s⟩ := ht H hx φ tx
  exact ⟨h.2.1, fun _ _ e => s.2.1.1 (Subtype.ext e)⟩

end StarSpectral

set_option maxHeartbeats 1200000 in
theorem starSpectral : StarSpectralStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L G K ht hs
  let B := (StarBounded.cut G.degree L).table K
  have eq (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ) (ty : y.G.Tempered y.ψ)
      (he : x.code = ⟨(B.P y).group, (B.packet y).label j⟩) : x.key = y := by
    have hg : x.key.G = y.G := (B.group_eq x.key).symm.trans
      ((congrArg B.index (congrArg Sigma.fst he)).trans (B.group_eq y))
    by_contra h
    exact disjoint (hs x.key y hg x.occ.property x.tempered ty x.good h)
      (atKey L ht x.key x.occ.property x.tempered).1 (atKey L ht y j.property ty).1
      ((L.presents _ _).2.mp x.tempered) ((L.presents _ _).2.mp ty) x.occ.val j.val he
  constructor
  · rintro ⟨x,tx,gx,i⟩ ⟨y,ty,gy,j⟩ e
    have h : x = y := eq ⟨x,tx,gx,i⟩ y j ty e
    subst y
    have hij : i = j := Subtype.ext ((atKey L ht x i.property tx).2 (eq_of_heq (Sigma.mk.inj e).2))
    subst j
    rfl
  · intro x y j ty e
    rw [← eq x y j ty e]
    exact x.good

end Langlands.Endoscopy.CoTempered
