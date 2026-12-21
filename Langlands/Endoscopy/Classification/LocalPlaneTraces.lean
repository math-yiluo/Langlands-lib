import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.Classification.LocalAubertTranspose
import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Endoscopy.Classification.LocalAubertFactor

/-! # Unweighted Aubert trace comparisons for a plane and its two factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {R : InfinitesimalData.{u,v,w,l} B.C}

namespace AubertRow
variable (X : B.AubertRow R x)

/-- A comparison for one row, with no conditions on component pairings.
The degree is two on the plane and zero on an empty factor. -/
structure PlaneComparison (M : B.Models) (d : ℕ) where
  occurrences : X.swap.old.Occ ≃ (B.packet x).Occ
  labels : ∀ j, (B.packet x).label (occurrences j) =
    (M (B.P x).group).dual (X.swap.old.label j)
  parity : ∀ j, (M (B.P x).group).rank (X.swap.old.label j) % 2 = d / 2
  computes : ∀ j, (M (B.P x).group).Computes (X.swap.old.label j)

/-- Use the point index in the coordinates of the original packet. -/
abbrev oldIndex : ℂ := (↑(B.pointIndex (B.P X.swap.original).group) : ℂ)⁻¹

theorem old_plane_trace {d : ℕ} (h : B.PlaneBlock (B.P x) d)
    (s : A (B.P X.swap.original).I) (f : B.S.Test (B.P X.swap.original).group) :
    B.pointDistribution (B.P X.swap.original) (B.packet X.swap.original) s f =
      X.oldIndex * ∑ j, X.oldTrace j f := by
  have hq : ∀ t, (B.P X.swap.original).family.centralRelations.mkQ t = 0 := by
    intro t
    obtain ⟨a, ha⟩ := X.swap.quotient.surjective
      ((B.P X.swap.original).family.centralRelations.mkQ t)
    obtain ⟨b, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective a
    rw [← ha, h.mkQ, map_zero]
  exact B.pointDistribution_eq _ hq s f

namespace PlaneComparison
variable {X} {M : B.Models} {d : ℕ} (T : X.PlaneComparison M d)

include T

theorem current_trace (h : B.PlaneBlock (B.P x) d) {J : B.Duality}
    (hJ : J = B.duality M) (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) :
    B.pointDistribution (B.P x) (B.packet x) s f =
      (-1 : ℂ) ^ (d / 2) * (X.oldIndex * ∑ j, X.virtualTrace J j s f) := by
  subst J
  have hv := virtual_of_computes M X T.computes
  rw [B.pointDistribution_eq _ h.mkQ]
  have hi : X.oldIndex = (↑(B.pointIndex (B.P x).group) : ℂ)⁻¹ := by
    unfold oldIndex
    rw [X.swap.group_eq]
  rw [hi, mul_left_comm]
  congr 1
  unfold rawTrace
  rw [← T.occurrences.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold virtualTrace
  rw [T.labels, hv _ _ _ hf]
  change _ = (-1 : ℂ) ^ (d / 2) *
    ((-1 : ℂ) ^ (M (B.P x).group).rank (X.swap.old.label j) * _)
  rw [neg_one_pow_eq_pow_mod_two ((M (B.P x).group).rank (X.swap.old.label j)), T.parity,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rfl

theorem current_connected (h : B.PlaneBlock (B.P x) d) {J : B.Duality}
    (hJ : J = B.duality M) (f : B.S.ConnectedTest (B.P x).group) :
    B.pointDistribution (B.P x) (B.packet x) 0 f.val =
      (-1 : ℂ) ^ (d / 2) * (X.oldIndex * ∑ j, X.virtualTrace J j 0 f.val) :=
  T.current_trace h hJ 0 f.val fun _ =>
    ⟨fun _ => f.property, fun h => (h (B.P x).family.plus.zero_mem).elim⟩

theorem multiplicityFree (ht : (B.packet X.swap.original).MultiplicityFree) :
    (B.packet x).MultiplicityFree := by
  intro j k hjk
  obtain ⟨j, rfl⟩ := T.occurrences.surjective j
  obtain ⟨k, rfl⟩ := T.occurrences.surjective k
  rw [T.labels, T.labels] at hjk
  have hl := (M (B.P x).group).dual_injective hjk
  have he := (X.swap.labels_apply j).trans (hl.trans (X.swap.labels_apply k).symm)
  exact congrArg T.occurrences (ht (X.swap.labels.injective he))

theorem prescribed (h : B.PlaneBlock (B.P x) 2) {J : B.Duality}
    (hJ : J = B.duality M) : X.Prescribed J := by
  subst J
  refine ⟨T.occurrences, T.labels, fun j s => ?_⟩
  unfold sign
  rw [h.mkQ, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, mul_one]
  have h0 : R.beta 0 = 1 := by simp [InfinitesimalData.beta, Parameter.DualPairs.pairCount]
  have hn : R.beta (B.P x).blocks ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hs : s = 0
  · obtain ⟨hp, hm⟩ := (B.plus_minus h s).1 hs
    rw [hp, hm, h0, mul_one, div_self hn]
  · obtain ⟨hp, hm⟩ := (B.plus_minus h s).2 hs
    rw [hp, hm, h0, one_mul, div_self hn]

end PlaneComparison
end AubertRow

private theorem cast_point {y : Key K} {P : ECR.Parameter.{u,v,w,i} B.C}
    (e : B.P y = P) (t : B.S.ConnectedTest P.group) :
    B.pointDistribution P (e ▸ B.packet y) 0 t.val =
    B.pointDistribution (B.P y) (B.packet y) 0
      ((congrArg ECR.Parameter.group e.symm ▸ t : B.S.ConnectedTest (B.P y).group)).val := by
  subst P
  rfl

/-- The ordered factor test may be read at any identified parameter key. -/
theorem Side.point_atKey {N : Multiset B.C.Block} (d : B.Side x N)
    {y : Key K} (e : d.key = y) (t : B.S.ConnectedTest d.factor.param.group) :
    B.pointDistribution d.factor.param (d.eq ▸ B.packet d.key) 0 t.val =
    B.pointDistribution (B.P y) (B.packet y) 0 (d.atKey e t).val := by
  subst y
  exact cast_point d.eq t

end Langlands.Endoscopy.Classification.PacketTable
