import Langlands.Ngo.Nonstandard.KernelIndexProof
import Langlands.Ngo.Nonstandard.HaarTransportProof
import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Compact open volumes and the matching criterion for Haar measures -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Langlands.Ngo.Nonstandard

universe u v

private lemma relIndex_pos {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K J : Subgroup G} (hc : IsCompact (K : Set G)) (ho : IsOpen (J : Set G)) :
    0 < J.relIndex K := by
  have := Haar.finiteIndex_subgroupOf_compact_open K J hc ho
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := J.subgroupOf K))

private lemma cancel_index {n : ℕ} (hn : 0 < n) {x y : ℝ≥0∞} :
    (n : ℝ≥0∞) * x = n * y ↔ x = y :=
  ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Compare the mass of `U` with the mass of its image by restriction to a
smaller open subgroup `L` on which the homomorphism is an isomorphism. -/
private lemma compare_subgroup {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {f : G →* H} {U L : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hL : IsCompactOpenIso f L) (hLU : L ≤ U) :
    let I := U.toSubgroup.map f
    let k := Nat.card ↥(U.toSubgroup ⊓ f.ker)
    IsOpen (I : Set H) ∧ 0 < k ∧
      (μ (U : Set G) = (k : ℝ≥0∞) * ν I ↔ μ (L : Set G) = ν (f '' (L : Set G))) := by
  let I := U.toSubgroup.map f
  let J := L.toSubgroup.map f
  have hJI : J ≤ I := Subgroup.map_mono (show L.toSubgroup ≤ U.toSubgroup from hLU)
  have hIo := Subgroup.isOpen_mono hJI hL.2.2.2
  have hIc : IsCompact (I : Set H) := hU.image hL.1
  have hidx := kernelIndex f L.toSubgroup U.toSubgroup hLU hL.2.2.1
  have hp : 0 < L.toSubgroup.relIndex U.toSubgroup := relIndex_pos hU L.isOpen
  have hμ := Haar.relIndex_mul_measure μ U.toSubgroup L.toSubgroup hU U.isOpen L.isOpen hLU
  have hν := Haar.relIndex_mul_measure ν I J hIc hIo hL.2.2.2 hJI
  refine ⟨hIo, Nat.pos_of_mul_pos_right (hidx ▸ hp), ?_⟩
  change μ U.toSubgroup = (Nat.card ↥(U.toSubgroup ⊓ f.ker) : ℝ≥0∞) * ν I ↔ μ L.toSubgroup = ν J
  rw [← hμ, ← hν, ← mul_assoc, ← Nat.cast_mul, ← hidx, cancel_index hp]

/-- The masses of arbitrary compact open subgroups give the matching criterion
with one kernel factor and the two relative indices in the target. -/
theorem haarIndex {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (μ : Measure G) (ν : Measure H) :
    HaarIndexStatement f U V μ ν := by
  rintro ⟨W, hW⟩ hU hV hμ hν I a b
  let k := Nat.card ↥(U.toSubgroup ⊓ f.ker)
  -- Compare U with each possible witness by restricting both to their intersection.
  have compare (A : OpenSubgroup G) (hA : IsCompactOpenIso f A) :
      IsOpen (I : Set H) ∧ 0 < k ∧
        (μ (U : Set G) = (k : ℝ≥0∞) * ν I ↔ μ (A : Set G) = ν (f '' (A : Set G))) := by
    let L := A ⊓ U
    have hLA : (L : Set G) ⊆ A := inf_le_left
    have hL : IsCompactOpenIso f L :=
      ⟨hA.1, hA.2.1.of_isClosed_subset L.isClosed hLA, hA.2.2.1.mono hLA,
        hA.isOpen_image L.isOpen hLA⟩
    obtain ⟨ho, hk, cU⟩ := compare_subgroup μ ν hU hL inf_le_right
    obtain ⟨_, _, cA⟩ := compare_subgroup μ ν hA.2.1 hL inf_le_left
    have hkA := kernelIndex f A.toSubgroup A.toSubgroup le_rfl hA.2.2.1
    rw [Subgroup.relIndex_self, Subgroup.relIndex_self, mul_one] at hkA
    rw [← hkA, Nat.cast_one, one_mul] at cA
    exact ⟨ho, hk, cU.trans cA.symm⟩
  obtain ⟨ho, hk, cW⟩ := compare W hW
  have hm : MatchesHaar f μ ν ↔ μ (U : Set G) = (k : ℝ≥0∞) * ν I := by
    constructor
    · rintro ⟨_, _, A, hA, he⟩
      exact (compare A hA).2.2.mpr he
    · exact fun he => ⟨hμ, hν, W, hW, cW.mp he⟩
  -- Compare the two target masses using their common open subgroup.
  have hc : IsCompact (I : Set H) := hU.image hW.1
  have ha : 0 < I.relIndex V.toSubgroup := relIndex_pos hV ho
  have hd : 0 < V.toSubgroup.relIndex I := relIndex_pos hc V.isOpen
  refine ⟨ha, Nat.mul_pos hk hd, hm.trans ?_⟩
  let C := I ⊓ V.toSubgroup
  have hC : IsOpen (C : Set H) := ho.inter V.isOpen
  have mI := Haar.relIndex_mul_measure ν I C hc ho hC inf_le_left
  have mV := Haar.relIndex_mul_measure ν V.toSubgroup C hV V.isOpen hC inf_le_right
  rw [show C.relIndex I = V.toSubgroup.relIndex I from Subgroup.inf_relIndex_left _ _] at mI
  rw [show C.relIndex V.toSubgroup = I.relIndex V.toSubgroup from
    Subgroup.inf_relIndex_right _ _] at mV
  have hvol : (I.relIndex V.toSubgroup : ℝ≥0∞) * ν I =
      (V.toSubgroup.relIndex I : ℝ≥0∞) * ν V.toSubgroup := by
    rw [← mI, ← mV, mul_left_comm]
  change _ ↔ (I.relIndex V.toSubgroup : ℝ≥0∞) * μ (U : Set G) =
    ((k * V.toSubgroup.relIndex I : ℕ) : ℝ≥0∞) * ν V.toSubgroup
  rw [Nat.cast_mul, mul_assoc, ← hvol, mul_left_comm (k : ℝ≥0∞), cancel_index ha]

end Langlands.Ngo.Nonstandard
