import Langlands.Endoscopy.Classification.OrderedAubert
import Langlands.Endoscopy.Classification.SwapDiscriminant
import Langlands.Endoscopy.Classification.OrderedSupport
import Langlands.Endoscopy.Classification.OrderedDescent
import Langlands.Endoscopy.Classification.OrderedImage
import Langlands.Endoscopy.Classification.OrderedDeep
import Mathlib.GroupTheory.IndexNormal

/-! # From orbital and compact level data to the ordered Aubert inputs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis
open scoped Classical
universe u v w i g r o a

namespace LocalGroup.Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)

/-- One compact level in the identity component suffices. It need not be the
level of the test whose constant term is being taken. -/
def InnerLevel : Prop :=
  ∃ (b : Subgroup.center C.M) (f : SchwartzBruhat C.M) (T : C.Level b f),
    ∀ k ∈ T.K, k.val ∈ L.identity

theorem InnerLevel.radical (h : C.InnerLevel) (hi : L.identity.toSubgroup.index = 2)
    (u : C.U) : u.val.val ∈ L.identity := by
  obtain ⟨b,f,T,hK⟩ := h
  obtain ⟨n,hn⟩ := T.contracts.exhaust u.val u.property
  let y := (C.M.subtype b.val) ^ n
  have hy : y.val * u.val.val * y.val⁻¹ ∈ L.identity.toSubgroup := hK _ hn
  have hconj := (Subgroup.normal_of_index_eq_two hi).conj_mem _ hy y.val⁻¹
  have he : y.val⁻¹ * (y.val * u.val.val * y.val⁻¹) * y.val⁻¹⁻¹ = u.val.val := by group
  rw [he] at hconj
  exact hconj

end LocalGroup.Cut

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace OrderedCuts
variable (Y : D.OrderedCuts x s)

/-- On an outer component one can use either square roots in the ambient
group or the exhaustion property of a compact level, separately at each cut. -/
def OuterRadicals : Prop :=
  B.C.kind (B.P x).group = .evenO → s ∉ (B.P x).family.plus →
    ∀ p, (∀ u : (Y.ambient.cut p).U, IsSquare u.val.val) ∨ (Y.ambient.cut p).InnerLevel

private theorem outer_index (hk : B.C.kind (B.P x).group = .evenO)
    (hs : s ∉ (B.P x).family.plus) : (B.group x).identity.toSubgroup.index = 2 := by
  have h : Nonempty (B.P x).I := by
    by_contra he
    have hz : s = 0 := funext fun j => (he ⟨j⟩).elim
    exact hs (hz.symm ▸ (B.P x).family.plus.zero_mem)
  obtain ⟨j⟩ := h
  have hj : (B.P x).block j ∈ (B.P x).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (by simp)))))
  have hpos : 0 < (B.index (B.P x).group).degree := by
    rw [B.group_eq, ← B.degree x]
    exact lt_of_lt_of_le (show 0 < B.C.dim ((B.P x).block j) from
      Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _))
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hj))
  exact (B.components _ hpos).trans (by rw [hk]; rfl)

theorem OuterRadicals.connected (h : Y.OuterRadicals) : Y.ConnectedRadicals := by
  intro p u
  by_cases ho : B.C.kind (B.P x).group = .evenO ∧ s ∉ (B.P x).family.plus
  · have hi := outer_index ho.1 ho.2
    rcases h ho.1 ho.2 p with sq | level
    · obtain ⟨z,hz⟩ := sq u
      rw [hz]
      exact Subgroup.mul_self_mem_of_index_two hi z
    · exact LocalGroup.Cut.InnerLevel.radical _ level hi u
  · have hi : B.acting x s ≤ (B.group x).identity := by
      unfold PacketTable.acting
      rw [ite_eq_right ho]
    exact hi u.val.property

/-- Geometric data on the fixed cuts. Tests at different Levi rows may have
different levels. The orbital formula and averages use the same lifts. -/
structure TestGeometry : Prop where
  realizes : Y.Realizes
  radicals : Y.OuterRadicals
  measured : Y.MeasuredDescent
  levi : Y.LeviMatches
  grid : Y.GridSpan
  lifts : ∀ p, ∃ L : Y.TestLifts p, L.Orbital ∧ L.CompactAverages

end OrderedCuts

/-- The conditional reductions used for ordered transfer. -/
structure OrderedCriteria : Prop where
  support : OrderedSupportStatement.{u,v,w,i,g,r,o,a}
  descent : OrderedDescentStatement.{u,v,w,i,g,r,o,a}
  lifting : OrderedLiftingStatement.{u,v,w,i,g,r,o,a}
  image : OrderedImageStatement.{u,v,w,i,g,r,o,a}
  deep : OrderedDeepStatement.{u,v,w,i,g,r,o,a}
  translate : Jacquet.DeepTranslateStatement.{g,g,r,r}

namespace OrderedCuts
variable {Y : D.OrderedCuts x s}

theorem TestGeometry.transfer (h : Y.TestGeometry) (C : OrderedCriteria.{u,v,w,i,g,r,o,a}) :
    Y.Realizes ∧ Y.PreservesSupport ∧ Y.Descent ∧ Y.SmoothTransfer ∧ Y.Lifts := by
  obtain ⟨matchLevi,split,lifts⟩ := C.lifting Y
  refine ⟨h.realizes, (C.support Y).2.1 (OuterRadicals.connected Y h.radicals),
    C.descent.2 Y h.measured, matchLevi.mp h.levi,
    lifts (split.mp ((C.image Y).mp h.grid)) ?_⟩
  intro p
  obtain ⟨L,ho,ha⟩ := h.lifts p
  exact ⟨L,ho,(C.deep C.translate).2 Y L ha⟩

theorem TestGeometry.inputs (h : Y.TestGeometry) (C : OrderedCriteria.{u,v,w,i,g,r,o,a})
    (signs : OrderedPacketSignsStatement.{u,v,w,i,g,r,o,a})
    (hp : ∀ z, B.Presents z)
    (oc : ∀ he : K = none, Nonempty (he ▸ B : PacketTable (W := W) none).OrdinaryCatalog)
    (hk : D.InnerKinds x s) (e : Y.rows.Relabel (D.packetRows x s)) (R : B.Models)
    (ambient : R.Induction x s Y.ambient) (pos : R.Induction (D.choice x s).pos.key 0 Y.pos)
    (neg : R.Induction (D.choice x s).neg.key 0 Y.neg) : Y.Inputs R :=
  ⟨ambient,pos,neg,(signs D x s (D.innerDiscriminants x s hp oc hk)).2 Y e,h.transfer C⟩

end OrderedCuts
end PacketTable.Transfers
end Langlands.Endoscopy.Classification
