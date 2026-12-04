import Langlands.Covering.KazhdanPatterson.KPSegmentAdjacentSort
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.CuspidalSupport.AdjacentFactorComparison

/-! # Identifying an extremal word in a multiplicity-free Jacquet filtration -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CentralEigenspaceSplitting
open SegmentFullJacquet (adjacentSwap)

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {A Y : SmoothRep.{0, uG, uV} ℂ G} {l m : ℕ}
  (s : ObjectRepFiltration A.obj l) (d : Fin l → ℂ) (z : G)
  (hz : ∀ g, z * g = g * z) (hd : Function.Injective d)
  (hgrade : ∀ i v, (s.gradedRepresentation i).ρ z v = d i • v)
  (hs : s.HasSimpleFactors)
  (j : Y.representation.IntertwiningMap A.representation) (hj : Function.Injective j)
  (hY : Nontrivial Y)

local notation "E" => fun i => eigenSubrep A.representation z hz (d i)

include hd hgrade hs hj hY in
private theorem range_eq_of_only_eigenspace (i₀ : Fin l)
    (honly : ∀ i, E i ≤ j.range → i = i₀) : j.range = E i₀ := by
  have hnon : j.range ≠ ⊥ := by
    obtain ⟨x, y, hxy⟩ := hY
    intro hbot
    have hz' (v : Y) : j v = 0 := by
      have hm : j v ∈ j.range := ⟨v, rfl⟩
      rwa [hbot] at hm
    exact hxy (hj ((hz' x).trans (hz' y).symm))
  have hsubset : j.range ≤ E i₀ := by
    apply (le_iff_eigenSubrep_le s z hz d hd hgrade hs j.range (E i₀)).mpr
    intro i hi
    rw [honly i hi]
  have hcontains : E i₀ ≤ j.range := by
    rcases eigenSubrep_le_or_inf_eq_bot s z hz d hd hgrade hs j.range i₀ with h | h
    · exact h
    · exact (hnon ((inf_eq_left.mpr hsubset).symm.trans h)).elim
  exact le_antisymm hsubset hcontains

private def equivOfSubrepresentationEq {S T : Subrepresentation A.representation} (h : S = T) :
    S.toRepresentation.Equiv T.toRepresentation := by
  subst T
  exact Representation.Equiv.refl _

/-- An injective image supported in only one graded word is equivalent to that word. -/
def equivOfOnlyJacquetEigenspace (i₀ : Fin l)
    (honly : ∀ i, E i ≤ j.range → i = i₀) :
    Y.representation.Equiv (s.gradedRepresentation i₀).ρ :=
  (CuspidalSupport.injectionRangeEquiv A Y j hj).trans
    ((equivOfSubrepresentationEq (range_eq_of_only_eigenspace s d z hz hd hgrade hs j hj hY i₀ honly)).trans
      (eigenEquivGraded s z hz d hd hgrade i₀))

variable (w : Fin l ≃ Equiv.Perm (Fin m))

local notation "Occurs" => fun q => eigenSubrep A.representation z hz (d (Equiv.symm w q)) ≤ j.range

/-- If the word support is closed under correcting adjacent descents and contains no adjacent
swap of the inducing word, its nonzero image is the inducing word. -/
def equivOfAscendingJacquetSupport
    (hclosed : ∀ q, Occurs q → ∀ k (hk : k + 1 < m),
      q ⟨k + 1, hk⟩ < q ⟨k, by omega⟩ → Occurs (q * adjacentSwap k hk))
    (hexclude : ∀ k (hk : k + 1 < m), ¬ Occurs (adjacentSwap k hk)) :
    Y.representation.Equiv (s.gradedRepresentation (w.symm 1)).ρ := by
  refine equivOfOnlyJacquetEigenspace s d z hz hd hgrade hs j hj hY (w.symm 1) ?_
  intro i hi
  have ho : Occurs (w i) := by simpa only [w.symm_apply_apply] using hi
  exact w.injective ((eq_one_of_adjacent_descent_closed (Occurs) hclosed hexclude (w i) ho).trans
    (w.apply_symm_apply 1).symm)

/-- The descending version uses closure under correcting adjacent ascents and excludes the
single adjacent swaps of the reversed word. -/
def equivOfDescendingJacquetSupport
    (hclosed : ∀ q, Occurs q → ∀ k (hk : k + 1 < m),
      q ⟨k, by omega⟩ < q ⟨k + 1, hk⟩ → Occurs (q * adjacentSwap k hk))
    (hexclude : ∀ k (hk : k + 1 < m), ¬ Occurs (Fin.revPerm * adjacentSwap k hk)) :
    Y.representation.Equiv (s.gradedRepresentation (w.symm Fin.revPerm)).ρ := by
  refine equivOfOnlyJacquetEigenspace s d z hz hd hgrade hs j hj hY (w.symm Fin.revPerm) ?_
  intro i hi
  have ho : Occurs (w i) := by simpa only [w.symm_apply_apply] using hi
  exact w.injective ((eq_revPerm_of_adjacent_ascent_closed (Occurs) hclosed hexclude (w i) ho).trans
    (w.apply_symm_apply Fin.revPerm).symm)

end Langlands.KazhdanPatterson
