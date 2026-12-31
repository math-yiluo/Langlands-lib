import Langlands.Endoscopy.CoTempered.MixedHeadSelection
import Langlands.Endoscopy.CoTempered.JacquetTower

/-! # Reading the base fiber and applying the two mixed comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint MixedPlane
open MixedTableScope MixedComponentSelectionTable
open scoped Classical
universe u g r i o w t v k a l h f s m
namespace MixedHead

/-- Both counts grow by one. Each bad pair would contribute two additional
blocks to the total count on the base side. -/
private theorem pure {C : Catalog.{t,v,k}} {X Y : ECR.Parameter.{t,v,k,i} C}
    {b : Unit → C.Block} (P : Places X Y b) (hy : Y.bad = 0) : X.bad = 0 := by
  have he := Fintype.card_congr P.idx
  have ht := congrArg Multiset.card P.total
  simp [ECR.Parameter.blocks, Catalog.expand, hy] at ht
  simp at he
  exact Multiset.card_eq_zero.mp (by omega)

/-- Recover the full multiset of labels from the pointwise reading rule on
named blocks. The argument only uses the rule on the support of `M`. -/
private theorem labels {W : Type w} {B : Type k} {I : Type i} [Fintype I]
    (a : I → B) (b : W × ℕ+ → B) (v : W) (M : TemperedBlockMultiset W) (L : I → W × ℕ)
    (h : Finset.univ.val.map a = M.map b)
    (read : ∀ j z, z ∈ M → a j = b z → L j = (z.1,z.2.val)) :
    (∀ j k, L j = L k → a j = a k) ∧ Finset.univ.val.map L = natBlocks M := by
  have find (j : I) : ∃ z ∈ M, b z = a j := by
    apply Multiset.mem_map.mp
    rw [← h]
    exact Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
  constructor
  · intro j k hjk
    obtain ⟨z,hz,ez⟩ := find j
    obtain ⟨w,hw,ew⟩ := find k
    rw [read j z hz ez.symm, read k w hw ew.symm] at hjk
    have eq : z = w := Prod.ext (Prod.mk.inj hjk).1 (Subtype.ext (Prod.mk.inj hjk).2)
    rw [← ez, ← ew, eq]
  -- Decode a block via any occurrence. The default is never used on the support.
  let D (x : B) := if hx : ∃ j, a j = x then L (Classical.choose hx) else (v,0)
  have db (z) (hz : z ∈ M) : D (b z) = (z.1,z.2.val) := by
    have mem : b z ∈ Finset.univ.val.map a := h.symm ▸ Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp mem
    have hx : ∃ j, a j = b z := ⟨j,hj⟩
    rw [show D (b z) = L (Classical.choose hx) by simp [D,hx]]
    exact read _ _ hz (Classical.choose_spec hx)
  calc
    _ = (Finset.univ.val.map a).map D := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ => ?_
      obtain ⟨z,hz,ez⟩ := find j
      exact (read j z hz ez.symm).trans ((db z hz).symm.trans (congrArg D ez))
    _ = natBlocks M := by
      rw [h, Multiset.map_map]
      exact Multiset.map_congr rfl db

private theorem within_change {V : Type t} [Group V] [TopologicalSpace V]
    {G H : Index (Quadratic V)} (a : RankChange G H) : Within G H := by
  obtain ⟨n, hn⟩ := a.degree
  exact ⟨a.same, by omega⟩
end MixedHead

set_option maxHeartbeats 3200000 in
open MixedHead in
/-- Construct both standard comparisons and the Jacquet selection input
using the residual comparison and its prescribed erasure map. -/
theorem mixedHeadSelection : MixedHeadSelectionStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,s,m} := by
  intro head desc trans ker select bound proj V _ _ K B W _ J Λ S R ok c C names P e x z p
    U T I E _ _ H A L hc range binary change present td te hx hz hd he sys seg
  obtain ⟨Q,hq⟩ := head desc trans ker U.baseLaws (present x) U.baseTemp (present _) td hx hd L.base
  obtain ⟨V',hv⟩ := head desc trans ker U.extLaws (present z) U.extTemp (present _) te hz he L.ext
  let M := MixedShift.replacement c.X C id rfl rfl
  have good := MixedHead.pure U.base.P P.pure'
  -- The placement and the replacement append the same single mixed block.
  have total : (B.P x).blocks = (remainder M).map names.block := by
    have h := U.base.P.total.symm.trans P.inducing'
    let a : W × ℕ+ × ℕ+ := (M.blocks.rho,⟨M.blocks.n+1,by omega⟩,2)
    change (B.P x).blocks + {names.block a} = M.blocks.residual.map names.block at h
    rw [show M.blocks.residual = remainder M + {a} from rfl,
      Multiset.map_add, Multiset.map_singleton] at h
    exact add_right_cancel h
  have hmap : Finset.univ.val.map (B.P x).block =
      M.blocks.base.map (fun b => names.block (b.1,b.2,1)) := by
    simpa only [ECR.Parameter.blocks, Catalog.expand, good, zero_add, Multiset.map_zero, add_zero,
      remainder, Multiset.map_map, Function.comp_def] using total
  obtain ⟨reads, blocks⟩ := labels _ _ C.ρ _ _ hmap L.label
  have rank := P.change₀
  rw [← P.group₀] at rank
  have Y : Choices L := ⟨Q,hq,V',hv,⟨U.baseTemp,good,reads⟩,blocks,
    notBinary P range (present _) binary sys.binary _ rfl le_rfl,
    within_change (rank.trans change)⟩
  exact ⟨Y,(select bound proj T H A _ I sys).2 Y.diagrams hc seg⟩

end Langlands.Endoscopy.CoTempered
