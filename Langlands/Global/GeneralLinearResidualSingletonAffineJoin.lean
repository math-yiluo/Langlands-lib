import Langlands.Global.GeneralLinearResidualIntervalCentreJoin
import Langlands.Global.GeneralLinearResidualIntervalJoin

/-!
# Affine centre coordinates on a singleton residue wall

We identify the real and imaginary parts of the old interval centres at a
singleton pole. Taking the length-weighted real centre and using the imaginary
join isometry gives the shifted parameter array of the merged interval.
-/

noncomputable section

open Complex

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- The real point on the slicing line at the crossing abscissa. -/
def singletonCrossingBase (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t j : Fin k) (u : IntervalCentreEuclideanSpace m d) : IntervalCentreSpace m d :=
  x + (singletonLinePole hm x t (intervalCentreDifference hm t j u) j 0).re •
    (intervalCentreEuclideanEquiv m d hm).symm u

theorem singletonCrossingBase_difference (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t j : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t j u) :
    (singletonCrossingBase hm x t j u).val t - (singletonCrossingBase hm x t j u).val j =
      ((m t + m j : ℕ) : ℝ) / 2 := by
  let e := intervalCentreEuclideanEquiv m d hm
  let c := intervalCentreDifference hm t j u
  have hdir : (e.symm u).val t - (e.symm u).val j = c :=
    (intervalCentreDifference_apply hm t j u).symm
  have hreal :
      (singletonLinePole hm x t c j 0).re * c = ((m j : ℝ) + 1) / 2 - (x.val t - x.val j) := by
    rw [singletonLinePole_re, div_mul_cancel₀ _ hc.ne']
  change (x.val t + (singletonLinePole hm x t c j 0).re * (e.symm u).val t) -
    (x.val j + (singletonLinePole hm x t c j 0).re * (e.symm u).val j) = _
  simp only [ht, Nat.cast_add, Nat.cast_one]
  linear_combination hreal + (singletonLinePole hm x t c j 0).re * hdir

/-- At the pole the real centres lie on the crossing wall and the imaginary
centres are obtained by projection along the slicing line. -/
theorem intervalCentreLine_at_singletonPole (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t j : Fin k} (htj : t ≠ j) (hrank : d t = d j) {u : IntervalCentreEuclideanSpace m d}
    (hc : 0 < intervalCentreDifference hm t j u) (w : IntervalCentreEuclideanSpace m d) (i : Fin k) :
    intervalCentreLine hm x u w
        (singletonLinePole hm x t (intervalCentreDifference hm t j u) j w) i =
      ((singletonCrossingBase hm x t j u).val i : ℂ) +
        ((intervalCentreEuclideanEquiv m d hm).symm
          (singletonCrossingProjection hm htj hrank hc w)).val i * I := by
  rw [coe_singletonCrossingProjection_eq_pole hm x htj hrank hc, map_add, map_smul]
  let e := intervalCentreEuclideanEquiv m d hm
  let c := intervalCentreDifference hm t j u
  let p := singletonLinePole hm x t c j w
  have hre : (singletonLinePole hm x t c j 0).re = p.re := by simp [p, singletonLinePole_re]
  change (x.val i : ℂ) + (e.symm w).val i * I + p * (e.symm u).val i =
    ((x.val i + (singletonLinePole hm x t c j 0).re * (e.symm u).val i : ℝ) : ℂ) +
      ((e.symm w).val i + p.im * (e.symm u).val i : ℝ) * I
  rw [hre]
  nth_rw 1 [← Complex.re_add_im p]
  push_cast
  ring

variable {n : ℕ} {length rank : Fin (n + 1) → ℕ}

/-- The joined real centre space on the crossing wall. At the merged slot the
common centre is the length-weighted mean of the two real centres. -/
def intervalCentreJoinBase (hm : ∀ i, 0 < length i) (t : Fin (n + 1)) (h : Fin n)
    (hrank : rank t = rank (t.succAbove h)) (x : IntervalCentreSpace length rank)
    (hx : x.val t - x.val (t.succAbove h) = ((length t + length (t.succAbove h) : ℕ) : ℝ) / 2) :
    IntervalCentreSpace (intervalJoinLengths length t h) (rank ∘ t.succAbove) := by
  let j := t.succAbove h
  let c := x.val j + (length t : ℝ) / 2
  let z (i : Fin n) := if i = h then c else x.val (t.succAbove i)
  have ht : (c : ℂ) + (length j : ℂ) / 2 = x.val t := by
    have hreal : c + (length j : ℝ) / 2 = x.val t := by
      push_cast at hx
      dsimp [c, j]
      linarith
    simpa only [ofReal_add, ofReal_div, ofReal_natCast, ofReal_ofNat] using
      congrArg Complex.ofReal hreal
  have hj : (c : ℂ) - (length t : ℂ) / 2 = x.val j := by
    have hreal : c - (length t : ℝ) / 2 = x.val j := add_sub_cancel_right _ _
    simpa only [ofReal_sub, ofReal_div, ofReal_natCast, ofReal_ofNat] using
      congrArg Complex.ofReal hreal
  have hweighted := intervalJoinEquiv_weightedCentre (length t) (length j)
    (Nat.add_pos_left (hm t) _) (c : ℂ) (rank j : ℂ)
  change (length t : ℂ) * (rank j : ℂ) * ((c : ℂ) + (length j : ℂ) / 2) +
    (length j : ℂ) * (rank j : ℂ) * ((c : ℂ) - (length t : ℂ) / 2) = _ at hweighted
  rw [ht, hj] at hweighted
  have hweightedReal : ((length t * rank j : ℕ) : ℝ) * x.val t +
      ((length j * rank j : ℕ) : ℝ) * x.val j =
        (((length t + length j) * rank j : ℕ) : ℝ) * c := by
    push_cast
    exact_mod_cast hweighted
  refine ⟨z, ?_⟩
  have hterm (i : Fin n) :
      ((intervalJoinLengths length t h i * (rank ∘ t.succAbove) i : ℕ) : ℝ) * z i =
        (if i = h then ((length t * rank t : ℕ) : ℝ) * x.val t else 0) +
          ((length (t.succAbove i) * rank (t.succAbove i) : ℕ) : ℝ) * x.val (t.succAbove i) := by
    by_cases hi : i = h
    · subst i
      simpa only [intervalJoinLengths, ite_eq_left rfl, ite_true, Function.comp_apply, z, hrank, j]
        using hweightedReal.symm
    · simp [intervalJoinLengths, z, hi]
  have hsum := LinearMap.mem_ker.mp x.property
  rw [intervalCentreForm_apply, Fin.sum_univ_succAbove _ t] at hsum
  rw [LinearMap.mem_ker, intervalCentreForm_apply]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hsum

private theorem intervalCentreJoinIsometry_coordinates (hm : ∀ i, 0 < length i)
    (t : Fin (n + 1)) (h : Fin n) (hrank : rank t = rank (t.succAbove h))
    (y : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ) :
    (intervalCentreEuclideanEquiv length rank hm).symm y.val =
      intervalCentreJoinLift length rank t h hrank
        ((intervalCentreEuclideanEquiv (intervalJoinLengths length t h) (rank ∘ t.succAbove)
          (intervalJoinLengths_pos hm t h)).symm ((intervalCentreJoinIsometry hm t h hrank).symm y)) := by
  obtain ⟨v, rfl⟩ := (intervalCentreJoinIsometry hm t h hrank).surjective y
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (intervalCentreEuclideanEquiv length rank hm).symm_apply_apply _

/-- The complex centres on the residue wall in the joined coordinates. -/
def singletonPoleJoinCentres (hm : ∀ i, 0 < length i) (x : IntervalCentreSpace length rank)
    {t : Fin (n + 1)} (ht : length t = 1) (h : Fin n) (hrank : rank t = rank (t.succAbove h))
    {u : IntervalCentreEuclideanSpace length rank} (hc : 0 < intervalCentreDifference hm t (t.succAbove h) u)
    (y : IntervalCentreEuclideanSpace (intervalJoinLengths length t h) (rank ∘ t.succAbove))
    (i : Fin n) : ℂ :=
  let x₀ := singletonCrossingBase hm x t (t.succAbove h) u
  let x' := intervalCentreJoinBase hm t h hrank x₀ (singletonCrossingBase_difference hm x ht hc)
  let y' := (intervalCentreEuclideanEquiv (intervalJoinLengths length t h) (rank ∘ t.succAbove)
    (intervalJoinLengths_pos hm t h)).symm y
  (x'.val i : ℂ) + y'.val i * I

/-- On the singleton pole the other intervals retain their centres, and the two
intervals in the crossing concatenate to the array with their joined centre. -/
theorem intervalCentreLine_singletonPole_join (hm : ∀ i, 0 < length i)
    (x : IntervalCentreSpace length rank) {t : Fin (n + 1)} (ht : length t = 1)
    (h : Fin n) (hrank : rank t = rank (t.succAbove h)) {u : IntervalCentreEuclideanSpace length rank}
    (hc : 0 < intervalCentreDifference hm t (t.succAbove h) u) (w : IntervalCentreEuclideanSpace length rank) :
    let j := t.succAbove h
    let p := singletonLinePole hm x t (intervalCentreDifference hm t j u) j w
    let y := (intervalCentreJoinIsometry hm t h hrank).symm
      (singletonCrossingProjection hm (t.ne_succAbove h) hrank hc w)
    let z := singletonPoleJoinCentres hm x ht h hrank hc y
    Fin.append (intervalArray (length t) (intervalCentreLine hm x u w p t))
        (intervalArray (length j) (intervalCentreLine hm x u w p j)) =
          intervalArray (length t + length j) (z h) ∧
      ∀ i ≠ h, intervalCentreLine hm x u w p (t.succAbove i) = z i := by
  intro j p y z
  let x₀ := singletonCrossingBase hm x t j u
  let y' := (intervalCentreEuclideanEquiv (intervalJoinLengths length t h) (rank ∘ t.succAbove)
    (intervalJoinLengths_pos hm t h)).symm y
  have hline (i : Fin (n + 1)) : intervalCentreLine hm x u w p i =
      (x₀.val i : ℂ) + (intervalCentreJoinLift length rank t h hrank y').val i * I := by
    rw [intervalCentreLine_at_singletonPole hm x (t.ne_succAbove h) hrank hc,
      intervalCentreJoinIsometry_coordinates hm t h hrank]
  have hz (i : Fin n) : z i =
      ((if i = h then x₀.val j + (length t : ℝ) / 2 else x₀.val (t.succAbove i) : ℝ) : ℂ) +
        y'.val i * I := rfl
  have hreal : x₀.val t - x₀.val j = ((length t + length j : ℕ) : ℝ) / 2 :=
    singletonCrossingBase_difference hm x ht hc
  have htCentre : intervalCentreLine hm x u w p t = z h + (length j : ℂ) / 2 := by
    rw [hline, hz, intervalCentreJoinLift_apply_self, ite_eq_left rfl]
    have hreal' : (x₀.val t : ℂ) - x₀.val j = ((length t + length j : ℕ) : ℂ) / 2 := by
      simpa only [ofReal_sub, ofReal_div, ofReal_natCast, ofReal_ofNat] using
        congrArg Complex.ofReal hreal
    push_cast at hreal' ⊢
    linear_combination hreal'
  have hjCentre : intervalCentreLine hm x u w p j = z h - (length t : ℂ) / 2 := by
    change intervalCentreLine hm x u w p (t.succAbove h) = _
    rw [hline, hz, intervalCentreJoinLift_apply_succAbove, ite_eq_left rfl]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [htCentre, hjCentre, append_intervalArray_join]
  · intro i hi
    rw [hline, hz, intervalCentreJoinLift_apply_succAbove, ite_eq_right hi]

end Langlands.Global.GeneralLinearResidual
