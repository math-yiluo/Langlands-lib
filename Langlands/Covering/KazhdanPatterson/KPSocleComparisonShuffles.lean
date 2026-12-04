import Langlands.Covering.KazhdanPatterson.KPSoclePairOrder
import Langlands.Covering.KazhdanPatterson.KPReducibilityComparisonProfiles

/-! # The Jacquet profiles of the socle of the comparison word are comparison shuffles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

/-- The block permutation of the comparison word `[a, k, …, 1, 0]` that moves its first label to
the position `k`, just before the last label: its positions `0, …, k - 1, k, k + 1` carry the
labels `1, …, k, 0, k + 1`. -/
def reducibilityComparisonReorder (k : ℕ) : Equiv.Perm (Fin (k + 2)) :=
  Fin.cycleRange ⟨k, by omega⟩

theorem reducibilityComparisonReorder_apply_self (k : ℕ) :
    reducibilityComparisonReorder k ⟨k, by omega⟩ = 0 :=
  Fin.cycleRange_self _

theorem reducibilityComparisonReorder_apply_last (k : ℕ) :
    reducibilityComparisonReorder k ⟨k + 1, by omega⟩ = Fin.last (k + 1) := by
  rw [reducibilityComparisonReorder, Fin.cycleRange_of_gt]
  · rfl
  · rw [Fin.lt_def]
    exact Nat.lt_succ_self k

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear ((k + 2) * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "B" => BlockShape.uniform (k + 2) d hd
local notation "I" => BlockShape.leviRootSubsetEquiv ((k + 2) * d) B

/-- **Profiles of the socle of the comparison word.** Let `A` be an irreducible cuspidal
representation of the uniform covered Levi with `k + 2` blocks and regular central character,
and let `V` be the irreducible socle of its normalized induction. Suppose that the induction of
`A` to the covered Levi merging the blocks `p` and `p + 1` is reducible for `1 ≤ p ≤ k`, and that
the induction of the reordered conjugate `kpUniformWord A (reducibilityComparisonReorder k)`
to the covered Levi merging the blocks `k` and `k + 1` is reducible. Then every Jacquet profile of
`V` is a comparison shuffle. -/
theorem HasKPUniformProfile.isReducibilityComparisonShuffle
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; A.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (hfin : letI := D.topology; ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A).HasFiniteLength)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; IsIrreducibleSocle ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A).representation V.representation)
    (hadj : ∀ (p : ℕ) (hp : p + 1 < k + 2), 0 < p →
      ¬ (letI := D.topology; ((kpLeviInduction σ D hn
        (kpUniform_roots_subset_adjacentMerge hd hp)).obj A).IsIrreducible))
    (hpair : ¬ (letI := D.topology; ((kpLeviInduction σ D hn
      (kpUniform_roots_subset_adjacentMerge hd (show k + 1 < k + 2 by omega))).obj
        (kpUniformWord hd σ D A (reducibilityComparisonReorder k))).IsIrreducible))
    (e : Equiv.Perm (Fin (k + 2))) (he : HasKPUniformProfile hd σ D hn A V e) :
    IsReducibilityComparisonShuffle e := by
  refine ⟨?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hp : i.val + 1 + 1 < k + 2 := by omega
    exact HasKPUniformProfile.adjacent_lt_of_not_isIrreducible hd σ D hn hp A hirr hc χ hχ hreg
      hfin V hV (hadj _ hp (Nat.succ_pos _)) e he
  · have hk : k + 1 < k + 2 := by omega
    have hg : reducibilityComparisonReorder k ⟨k, by omega⟩ <
        reducibilityComparisonReorder k ⟨k + 1, hk⟩ := by
      rw [reducibilityComparisonReorder_apply_self, reducibilityComparisonReorder_apply_last]
      exact Fin.last_pos
    have h := HasKPUniformProfile.conj_lt_of_not_isIrreducible hd σ D hn hk A hirr hc χ hχ hreg
      hfin V hV (reducibilityComparisonReorder k) hg hpair e he
    unfold ProfilePrecedes at h
    rwa [reducibilityComparisonReorder_apply_self, reducibilityComparisonReorder_apply_last] at h

end Langlands.KazhdanPatterson
