import Langlands.Group.GL.UpperBruhatFiltration
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Permutations for extracting a segment suffix

The suffix step of Mœglin–Waldspurger keeps an initial prefix, then places the
chosen entries in reverse order, followed by the unchosen entries in their
original order. When one extends the suffix by an earlier entry and moves the
cut to the left, each newly inverted pair had increasing original indices.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {r : ℕ}

private def segmentSuffixKey (cut : ℕ) (chosen : Finset (Fin r)) (j : Fin r) : ℕ :=
  if j.val < cut then j.val
  else if j ∈ chosen then 2 * r - j.val
  else 2 * r + j.val + 1

private theorem segmentSuffixKey_injective (cut : ℕ) (chosen : Finset (Fin r)) :
    Function.Injective (segmentSuffixKey cut chosen) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold segmentSuffixKey at h
  split_ifs at h <;> omega

/-- The new position of each index after keeping a prefix and extracting a reversed suffix. -/
def segmentSuffixPosition (cut : ℕ) (chosen : Finset (Fin r)) : Equiv.Perm (Fin r) :=
  (Tuple.sort (segmentSuffixKey cut chosen))⁻¹

private theorem segmentSuffixPosition_lt_iff
    (cut : ℕ) (chosen : Finset (Fin r)) (i j : Fin r) :
    segmentSuffixPosition cut chosen i < segmentSuffixPosition cut chosen j ↔
      segmentSuffixKey cut chosen i < segmentSuffixKey cut chosen j := by
  have hsort : StrictMono (segmentSuffixKey cut chosen ∘ Tuple.sort (segmentSuffixKey cut chosen)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((segmentSuffixKey_injective _ _).comp (Tuple.sort _).injective)
  simpa [Function.comp_def, segmentSuffixPosition] using
    (hsort.lt_iff_lt (a := segmentSuffixPosition cut chosen i)
      (b := segmentSuffixPosition cut chosen j)).symm

private theorem original_lt_of_segmentSuffixTransition
    {c d : ℕ} {head i j : Fin r} {chosen : Finset (Fin r)}
    (hc : c ≤ head.val) (hd : head.val < d)
    (hold : segmentSuffixPosition d chosen i < segmentSuffixPosition d chosen j)
    (hnew : segmentSuffixPosition c (insert head chosen) j <
      segmentSuffixPosition c (insert head chosen) i) :
    i < j := by
  rw [segmentSuffixPosition_lt_iff] at hold hnew
  by_contra! hji
  have hjiVal : j.val ≤ i.val := hji
  have hj : d ≤ j.val := by
    by_contra! hj
    have hi := i.isLt
    unfold segmentSuffixKey at hold
    split_ifs at hold <;> omega
  have hi : d ≤ i.val := hj.trans hjiVal
  have hci : c ≤ i.val := by omega
  have hcj : c ≤ j.val := by omega
  have hne_i : i ≠ head := by
    intro heq
    subst i
    omega
  have hne_j : j ≠ head := by
    intro heq
    subst j
    omega
  simp only [segmentSuffixKey, not_lt.mpr hi, not_lt.mpr hj, ite_false] at hold
  simp only [segmentSuffixKey, not_lt.mpr hci, not_lt.mpr hcj, ite_false,
    Finset.mem_insert, hne_i, hne_j, false_or] at hnew
  exact lt_asymm hold hnew

/-- The old parameter difference has nonnegative real part on every inversion of
the transition to the enlarged suffix, provided the original real parts decrease. -/
theorem segmentSuffixTransition_inversion_nonneg
    {c d : ℕ} {head : Fin r} {chosen : Finset (Fin r)}
    (hc : c ≤ head.val) (hd : head.val < d)
    {lam : Fin r → ℂ} (hlam : Antitone fun i => (lam i).re)
    {p : Fin r × Fin r}
    (hp : p ∈ permutationInversions r
      (segmentSuffixPosition c (insert head chosen) * (segmentSuffixPosition d chosen)⁻¹)) :
    0 ≤ (lam ((segmentSuffixPosition d chosen)⁻¹ p.1) -
      lam ((segmentSuffixPosition d chosen)⁻¹ p.2)).re := by
  let old := segmentSuffixPosition d chosen
  change p ∈ permutationInversions r (segmentSuffixPosition c (insert head chosen) * old⁻¹)
    at hp
  rw [mem_permutationInversions_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hp
  have hold : old (old⁻¹ p.1) < old (old⁻¹ p.2) := by simpa using hp.1
  have h := original_lt_of_segmentSuffixTransition hc hd hold hp.2
  rw [Complex.sub_re]
  exact sub_nonneg.mpr (hlam h.le)

/-- The length of the initial interval of real exponents at least `bound`,
when `level` is weakly decreasing. -/
def segmentSuffixCut (level : Fin r → ℝ) (bound : ℝ) : ℕ :=
  (Finset.univ.filter fun i => bound ≤ level i).sup fun i => i.val + 1

theorem lt_segmentSuffixCut_iff {level : Fin r → ℝ} (hlevel : Antitone level)
    {i : Fin r} {bound : ℝ} :
    i.val < segmentSuffixCut level bound ↔ bound ≤ level i := by
  rw [segmentSuffixCut, Finset.lt_sup_iff]
  constructor
  · rintro ⟨j, hj, hij⟩
    have hij' : i ≤ j := by
      change i.val ≤ j.val
      omega
    exact (Finset.mem_filter.mp hj).2.trans (hlevel hij')
  · intro hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Nat.lt_succ_self _⟩

/-- The entries between consecutive suffix cuts have exponents within one step
of the exponent of the entry being added. -/
theorem segmentSuffixStep_between {level : Fin r → ℝ} (hlevel : Antitone level)
    {head i : Fin r}
    (hc : segmentSuffixCut level (level head + 1) ≤ i.val)
    (hd : i.val < segmentSuffixCut level (level head)) :
    level head ≤ level i ∧ level i < level head + 1 :=
  ⟨(lt_segmentSuffixCut_iff hlevel).mp hd,
    lt_of_not_ge fun hi => (not_lt.mpr hc) ((lt_segmentSuffixCut_iff hlevel).mpr hi)⟩

/-- The two cuts at the successive exponents of a segment satisfy the
transition's strip condition. -/
theorem segmentSuffixStep_inversion_nonneg
    {head : Fin r} {chosen : Finset (Fin r)} {lam : Fin r → ℂ}
    (hlam : Antitone fun i => (lam i).re) {p : Fin r × Fin r}
    (hp : let level := fun i => (lam i).re
      let c := segmentSuffixCut level ((lam head).re + 1)
      let d := segmentSuffixCut level (lam head).re
      p ∈ permutationInversions r
        (segmentSuffixPosition c (insert head chosen) * (segmentSuffixPosition d chosen)⁻¹)) :
    let d := segmentSuffixCut (fun i => (lam i).re) (lam head).re
    0 ≤ (lam ((segmentSuffixPosition d chosen)⁻¹ p.1) -
      lam ((segmentSuffixPosition d chosen)⁻¹ p.2)).re := by
  have hc : segmentSuffixCut (fun i => (lam i).re) ((lam head).re + 1) ≤ head.val := by
    apply le_of_not_gt
    intro h
    have h' := (lt_segmentSuffixCut_iff hlam).mp h
    linarith
  have hd : head.val < segmentSuffixCut (fun i => (lam i).re) (lam head).re :=
    (lt_segmentSuffixCut_iff hlam).mpr le_rfl
  exact segmentSuffixTransition_inversion_nonneg hc hd hlam hp

end Langlands.NormalizedIntertwining.Archimedean
