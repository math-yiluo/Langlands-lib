import Langlands.Endoscopy.Classification.OrderedSupport
import Mathlib.GroupTheory.IndexNormal

/-! # Component support on the Levi of the acting group -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Filter HarmonicAnalysis Packet MeasureTheory
open scoped Classical _root_.Topology
universe u v w i g r o a

namespace OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)

private theorem outer_index (he : B.C.kind (B.P x).group = .evenO)
    (hs : s ∉ (B.P x).family.plus) : (B.group x).identity.toSubgroup.index = 2 := by
  have h : Nonempty (B.P x).I := by
    by_contra h
    have hz : s = 0 := funext fun j => (h ⟨j⟩).elim
    exact hs (hz.symm ▸ (B.P x).family.plus.zero_mem)
  obtain ⟨j⟩ := h
  have hj : (B.P x).block j ∈ (B.P x).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (by simp)))))
  have hd : 0 < (B.index (B.P x).group).degree := by
    rw [B.group_eq, ← B.degree x]
    exact lt_of_lt_of_le (show 0 < B.C.dim ((B.P x).block j) from
      Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _))
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hj))
  have hi := B.components _ hd
  rw [he] at hi
  exact hi

private theorem inner_mem (hs : s ∈ (B.P x).family.plus) (y : (B.acting x s).toSubgroup) :
    y.val ∈ (B.group x).identity := by
  have hy : y.val ∈ B.acting x s := y.property
  simpa [PacketTable.acting, hs] using hy

private theorem connected_of_contracts
    (hc : B.C.kind (B.P x).group = .evenO → s ∉ (B.P x).family.plus →
      ∀ p, ∃ b, (Y.ambient.cut p).Contracts b) : Y.ConnectedRadicals := by
  intro p u
  by_cases he : B.C.kind (B.P x).group = .evenO
  · by_cases hs : s ∈ (B.P x).family.plus
    · exact inner_mem hs u.val
    obtain ⟨b, hb⟩ := hc he hs p
    have h := (continuous_subtype_val.tendsto (1 : (B.acting x s).toSubgroup)).comp (hb u)
    have h₁ : (1 : (B.acting x s).toSubgroup).val ∈ (B.group x).identity :=
      (B.group x).identity.one_mem
    obtain ⟨n, hn⟩ := (h.eventually ((B.group x).identity.isOpen.mem_nhds h₁)).exists
    let t := b.val.val.val ^ n
    change t * u.val.val * t⁻¹ ∈ (B.group x).identity.toSubgroup at hn
    have hconj := (Subgroup.normal_of_index_eq_two (outer_index he hs)).conj_mem _ hn t⁻¹
    simpa [mul_assoc] using hconj
  · exact B.Y.connected _ he _

private theorem constant_zero (he : B.C.kind (B.P x).group = .evenO)
    (hs : s ∉ (B.P x).family.plus) (hr : Y.ConnectedRadicals) (p : Y.P)
    (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f)
    (m : (Y.ambient.cut p).M) (hm : m ∈ (Y.ambient.cut p).leviGroup.identity) :
    (Y.ambient.cut p).constant f m = 0 := by
  let C := Y.ambient.cut p
  let P := C.chart
  let G := TwistedSpace.ofAut (MulEquiv.refl (B.acting x s).toSubgroup)
  have hz (z : P.U × P.K) : LocalGroup.Cut.test (B.group x) (B.acting x s) f
      (G.conj z.2.val (G.right (P.j m) z.1.val)) = 0 := by
    have hu : z.1.val.val ∈ (B.group x).identity :=
      hr p ⟨z.1.val, C.radical ▸ z.1.property⟩
    rw [show P.j m = m.val from C.embedding m]
    change f.val (z.2.val.val⁻¹ * (m.val.val * z.1.val.val) * z.2.val.val) = 0
    apply (hf he).2 hs
    have hmu : m.val.val * z.1.val.val ∈ (B.group x).identity.toSubgroup :=
      (B.group x).identity.mul_mem hm hu
    have hconj := (Subgroup.normal_of_index_eq_two (outer_index he hs)).conj_mem _ hmu z.2.val.val⁻¹
    rw [inv_inv] at hconj
    exact hconj
  change P.constant 1 (LocalGroup.Cut.test (B.group x) (B.acting x s) f) m = 0
  unfold SimultaneousTransfer.ParabolicChart.constant
  simp only [show TwistedSpace.ofAut (MulEquiv.refl (B.acting x s).toSubgroup) = G from rfl,
    hz, mul_zero, integral_zero]

private theorem preserves (hr : Y.ConnectedRadicals) : Y.PreservesSupport := by
  intro p f hf he
  exact ⟨fun hs m hm => (hm (inner_mem hs m.val)).elim,
    fun hs => Y.constant_zero he hs hr p f hf⟩

private theorem even (p : Y.P) (h : SchwartzBruhat (Y.ambient.cut p).M)
    (hh : Y.Supported p h) (b : (Y.ambient.cut p).M) (n : ℕ) :
    Y.Supported p (GroupAction.leftTests (b ^ (2 * n)) h) := by
  intro he
  refine ⟨fun hs m hm => (hm (inner_mem hs m.val)).elim, fun hs m hm => ?_⟩
  rw [GroupAction.leftTests_apply]
  apply (hh he).2 hs
  change (b.val.val ^ (2 * n))⁻¹ * m.val.val ∈ (B.group x).identity.toSubgroup
  rw [pow_mul]
  exact (B.group x).identity.mul_mem ((B.group x).identity.inv_mem
    ((B.group x).identity.pow_mem (Subgroup.sq_mem_of_index_two (outer_index he hs) _) n)) hm

end OrderedCuts

theorem orderedSupport : OrderedSupportStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x s Y
  exact ⟨Y.connected_of_contracts, Y.preserves, Y.even⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers
