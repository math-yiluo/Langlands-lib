import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Minimal

/-! # Maximal commutative subgroups

A subgroup of a group is maximal commutative when it is commutative and no strictly larger
subgroup is commutative. This holds exactly when the subgroup is its own centralizer. -/

namespace Langlands.GroupTheory

variable {G : Type*} [Group G]

/-- A subgroup is maximal commutative when it is maximal among the commutative subgroups. -/
def IsMaximalCommutative (M : Subgroup G) : Prop :=
  Maximal (fun H : Subgroup G => IsMulCommutative H) M

/-- A subgroup is maximal commutative exactly when it equals its centralizer. -/
theorem isMaximalCommutative_iff_centralizer_eq (M : Subgroup G) :
    IsMaximalCommutative M ↔ Subgroup.centralizer (M : Set G) = M := by
  constructor
  · intro hM
    have hcomm : IsMulCommutative M := hM.prop
    refine le_antisymm (fun e he => ?_) (Subgroup.le_centralizer_iff_isMulCommutative.mpr hcomm)
    have hpair : (insert e (M : Set G)).Pairwise Commute := by
      intro a ha b hb _
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Commute.refl _
      · exact (Subgroup.mem_centralizer_iff.mp he b hb).symm
      · exact Subgroup.mem_centralizer_iff.mp he a ha
      · exact Subgroup.mem_centralizer_iff.mp
          (Subgroup.le_centralizer_iff_isMulCommutative.mpr hcomm hb) a ha
    have hle : M ≤ Subgroup.closure (insert e (M : Set G)) := fun m hm =>
      Subgroup.subset_closure (Set.mem_insert_of_mem e hm)
    exact hM.le_of_ge (Subgroup.isMulCommutative_closure hpair) hle
      (Subgroup.subset_closure (Set.mem_insert e _))
  · intro hc
    refine ⟨Subgroup.le_centralizer_iff_isMulCommutative.mp hc.ge, fun N hN hMN => ?_⟩
    calc N ≤ Subgroup.centralizer (N : Set G) :=
          Subgroup.le_centralizer_iff_isMulCommutative.mpr hN
      _ ≤ Subgroup.centralizer (M : Set G) := Subgroup.centralizer_le hMN
      _ = M := hc

/-- A maximal commutative subgroup is commutative. -/
theorem IsMaximalCommutative.isMulCommutative {M : Subgroup G} (hM : IsMaximalCommutative M) :
    IsMulCommutative M :=
  hM.prop

/-- A maximal commutative subgroup contains the centre. -/
theorem IsMaximalCommutative.center_le {M : Subgroup G} (hM : IsMaximalCommutative M) :
    Subgroup.center G ≤ M := by
  rw [← (isMaximalCommutative_iff_centralizer_eq M).mp hM]
  exact Subgroup.center_le_centralizer _

end Langlands.GroupTheory
