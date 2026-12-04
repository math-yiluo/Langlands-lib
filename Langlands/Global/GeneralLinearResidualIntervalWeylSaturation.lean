import Langlands.Global.GeneralLinearResidualIntervalCancellation
import Langlands.Global.GeneralLinearResidualIntervalJoin
import Langlands.Global.GeneralLinearResidualPairRatio
import Mathlib.Order.Fin.Basic

/-! # Saturation of interval Weyl sums by equality transpositions -/

noncomputable section

open Filter Set

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile)

variable {ι J C : Type*} [Fintype ι] [LinearOrder ι]
  [Fintype J] (m : J → ℕ) (e : ∀ b, Fin (m b + 1) → ι)

/-- Inversions of a Weyl permutation within a single interval. -/
def intervalInversions (w : Equiv.Perm ι) (b : J) :
    Finset (Fin (m b + 1) × Fin (m b + 1)) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w (e b p.2) < w (e b p.1)

omit [Fintype ι] [Fintype J] in
/-- If the order on an interval is reversed somewhere, there is an
inversion of two successive positions. -/
theorem exists_adjacent_intervalInversion (w : Equiv.Perm ι) (b : J)
    (he : Function.Injective (e b)) (hw : ¬ StrictMono (fun j => w (e b j))) :
    ∃ j : Fin (m b), (j.castSucc, j.succ) ∈ intervalInversions m e w b := by
  have hbad : ∃ j : Fin (m b), ¬ w (e b j.castSucc) < w (e b j.succ) := by
    by_contra! h
    exact hw (Fin.strictMono_iff_lt_succ.mpr h)
  obtain ⟨j, hj⟩ := hbad
  have hlt : j.castSucc < j.succ := by exact Nat.lt_succ_self j.val
  have hne : w (e b j.succ) ≠ w (e b j.castSucc) :=
    fun h => hlt.ne (he (w.injective h)).symm
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, lt_of_le_of_ne (le_of_not_gt hj) hne⟩⟩

/-- The factors of the completed global scalar from inversions within
intervals. Each factor is evaluated on the interval with the indicated centre. -/
def internalIntervalInversionScalar (Λ : J → ℂ → ℂ) (w : Equiv.Perm ι) (z : J → ℂ) : ℂ :=
  ∏ b, ∏ ij ∈ intervalInversions m e w b,
    pairNormalizingRatio (Λ b) (intervalArray (m b + 1) (z b) ij.2 -
      intervalArray (m b + 1) (z b) ij.1)

omit [Fintype ι] in
/-- The internal factors vanish on the interval plane if the Weyl term
fails to preserve order on any interval. The adjacent inversion supplies
the zero at `-1`, and the common centre cancels. -/
theorem internalIntervalInversionScalar_eq_zero {Λ D ε : J → ℂ → ℂ} {cond : J → Prop}
    (hΛ : ∀ b, HasSimplePoleProfile (Λ b) (cond b)) (hpole : ∀ b, cond b)
    (hε : ∀ b, Continuous (ε b)) (hε₀ : ∀ b s, ε b s ≠ 0)
    (hD : ∀ b s, 1 < s.re → AnalyticAt ℂ (D b) s ∧ D b s ≠ 0)
    (hFE : ∀ b, ∀ᶠ s in codiscrete ℂ, Λ b s = ε b s * D b (1 - s))
    (he : ∀ b, Function.Injective (e b))
    (w : Equiv.Perm ι) (z : J → ℂ)
    (hw : ¬ ∀ b, StrictMono (fun j => w (e b j))) :
    internalIntervalInversionScalar m e Λ w z = 0 := by
  classical
  obtain ⟨b, hb⟩ := not_forall.mp hw
  obtain ⟨j, hj⟩ := exists_adjacent_intervalInversion m e w b (he b) hb
  unfold internalIntervalInversionScalar
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  apply Finset.prod_eq_zero hj
  have hdiff : intervalArray (m b + 1) (z b) j.succ -
      intervalArray (m b + 1) (z b) j.castSucc = -1 := by
    simp only [intervalArray, intervalExponent, Fin.val_succ, Fin.val_castSucc,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff]
  simpa using
    (pairNormalizingRatio_analyticAt_and_zero_iff (hΛ b) (hpole b) (hε b) (hε₀ b) (hD b)
      (hFE b) (j := 1) Nat.one_pos).2.mpr rfl

variable {m e}

/-- The enlargement of a set of permutations by right multiplication
by the subgroup of chosen equality transpositions. -/
def saturateIntervalWeylSupport (H : Subgroup (Equiv.Perm ι)) (W : Finset (Equiv.Perm ι)) :
    Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter fun u => ∃ w ∈ W, ∃ h ∈ H, w * h = u

theorem mem_saturateIntervalWeylSupport
    {H : Subgroup (Equiv.Perm ι)} {W : Finset (Equiv.Perm ι)} {u : Equiv.Perm ι} :
    u ∈ saturateIntervalWeylSupport H W ↔ ∃ w ∈ W, ∃ h ∈ H, w * h = u := by
  classical
  simp [saturateIntervalWeylSupport]

theorem subset_saturateIntervalWeylSupport (H : Subgroup (Equiv.Perm ι))
    (W : Finset (Equiv.Perm ι)) : W ⊆ saturateIntervalWeylSupport H W :=
  fun w hw => mem_saturateIntervalWeylSupport.mpr ⟨w, hw, 1, H.one_mem, mul_one _⟩

theorem mul_mem_saturateIntervalWeylSupport
    {H : Subgroup (Equiv.Perm ι)} {W : Finset (Equiv.Perm ι)}
    {u h : Equiv.Perm ι} (hu : u ∈ saturateIntervalWeylSupport H W) (hh : h ∈ H) :
    u * h ∈ saturateIntervalWeylSupport H W := by
  obtain ⟨v, hv, g, hg, rfl⟩ := mem_saturateIntervalWeylSupport.mp hu
  exact mem_saturateIntervalWeylSupport.mpr ⟨v, hv, g * h, H.mul_mem hg hh, (mul_assoc _ _ _).symm⟩

/-- Enlarging the Weyl sum preserves matching of the inducing labels.
The source labels are constant under the equality subgroup. -/
theorem matches_labels_on_saturateIntervalWeylSupport
    (a b : ι → C) (H : Subgroup (Equiv.Perm ι)) (W : Finset (Equiv.Perm ι))
    (hH : ∀ h ∈ H, ∀ i, a (h i) = a i)
    (hW : ∀ w ∈ W, ∀ i, b (w i) = a i)
    {u : Equiv.Perm ι} (hu : u ∈ saturateIntervalWeylSupport H W) (i : ι) :
    b (u i) = a i := by
  obtain ⟨v, hv, h, hh, rfl⟩ := mem_saturateIntervalWeylSupport.mp hu
  exact (hW v hv (h i)).trans (hH h hh i)

/-- On the interval plane the enlarged Weyl sum has its original value,
provided the added terms can have no poles from the remaining factors.
That regularity enters here through the factorization of their restrictions. -/
theorem sum_saturateIntervalWeylSupport_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] (Λ : J → ℂ → ℂ)
    (H : Subgroup (Equiv.Perm ι)) (W : Finset (Equiv.Perm ι)) (z : J → ℂ)
    (a : Equiv.Perm ι → V)
    (hzero : ∀ w ∈ saturateIntervalWeylSupport H W, w ∉ W →
      internalIntervalInversionScalar m e Λ w z = 0) :
    (∑ w ∈ saturateIntervalWeylSupport H W, internalIntervalInversionScalar m e Λ w z • a w) =
      ∑ w ∈ W, internalIntervalInversionScalar m e Λ w z • a w := by
  symm
  refine Finset.sum_subset (subset_saturateIntervalWeylSupport H W) fun w hw hnot => ?_
  rw [hzero w hw hnot, zero_smul]

end Langlands.Global.GeneralLinearResidual
