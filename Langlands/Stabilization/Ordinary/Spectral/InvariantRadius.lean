import Langlands.TraceFormula.Ordinary.Invariant

/-! Ordinary invariant forms on a level and the support needed for shifted radius sums. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

open scoped Classical NNReal
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantRadius

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F}
  {B : LeviInputs S} {L : B.Level} (W : L.Transforms.{v}) (P : B.Spectra.{u})

/-- Radii of the cuspidal labels surviving central projection at any Levi. -/
def centralRadii : Set ℝ :=
  {t | ∃ (M : S.Levi) (a : (P M).X),
    (P M).terms.χ a = (B.group M).A.ζ.comp (CentralFibre.inclusion (B.group M).A.Z) ∧
    infinitesimalRadius F (B.group M).G (B.group M).smooth (P M).C ((P M).ν a) = t}

theorem centralRadii_nonneg : centralRadii P ⊆ Set.Ici 0 := by
  rintro _ ⟨M, a, _, rfl⟩
  exact infinitesimalRadius_nonneg _ _ _ _ _

variable (hJ : ∀ M, ∀ g : (B.group M).A.D.normOne,
  HasSum (fun a => (P M).terms.J a g) ((B.group M).T.normOneJ g.val))

include hJ in
theorem linear (N : S.Levi) (t : ℝ) (c : ℂ) (f g : L.Tests N) :
    invariantAtOn W P t N (c • f + g) =
      c * invariantAtOn W P t N f + invariantAtOn W P t N g := by
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    simp only [invariantAtOn_eq W P t N,
      ← (B.group N).JAtLinear_apply (P N) (L.atLevi N) (hJ N), map_add, map_smul, smul_eq_mul]
    rw [mul_sub, sub_add_sub_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases h : M < N
    · simp only [dite_eq_left h, ih M h]
      ring
    · simp [h]

/-- The linear form of (3.2) on the ambient group. -/
def form (t : ℝ) : L.Tests S.ambient →ₗ[ℂ] ℂ where
  toFun := invariantAt W P t
  map_add' f g := by
    simpa [invariantAt] using linear W P hJ S.ambient t 1 f g
  map_smul' c f := by
    have hz : invariantAtOn W P t S.ambient 0 = 0 := by
      have he := linear W P hJ S.ambient t 1 0 0
      simp only [one_smul, add_zero, one_mul] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa only [invariantAt, add_zero, hz, smul_eq_mul, RingHom.id_apply] using
      linear W P hJ S.ambient t c f 0

theorem hasSum_form (f : L.Tests S.ambient) :
    HasSum (fun t => form W P hJ t f) (invariant W f) :=
  hasSum_invariantAt W P hJ f

/-- The linear form of (2.2) at the same level. -/
def total : L.Tests S.ambient →ₗ[ℂ] ℂ where
  toFun := invariant W
  map_add' f g := by
    have he := hasSum_form W P hJ (f + g)
    simp only [map_add] at he
    exact he.unique ((hasSum_form W P hJ f).add (hasSum_form W P hJ g))
  map_smul' c f := by
    have he := hasSum_form W P hJ (c • f)
    simp only [map_smul] at he
    exact he.unique ((hasSum_form W P hJ f).const_smul c)

include hJ in
theorem zero_outside {t : ℝ} (ht : t ∉ centralRadii P) (N : S.Levi) (f : L.Tests N) :
    invariantAtOn W P t N f = 0 := by
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    rw [invariantAtOn_eq, Finset.sum_eq_zero, sub_zero]
    · rw [← (B.group N).JAtLinear_apply (P N) (L.atLevi N) (hJ N)]
      change (∑' a : TestCompacts.radiusFibre (B.group N).smooth (P N).C (P N).ν t,
        (P N).terms.selected (B.group N).A.ζ a.val ((L.atLevi N).lift f)) = 0
      refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
      intro a
      have ha : (P N).terms.χ a.val ≠ (B.group N).A.ζ.comp
          (CentralFibre.inclusion (B.group N).A.Z) := fun e => ht ⟨N, a.val, e, a.property⟩
      simp [CentralSeries.selected, Set.indicator, ha]
    · intro M _
      split
      · next h => rw [ih M h, mul_zero]
      · rfl

theorem support_form (f : L.Tests S.ambient) :
    (Function.support fun t => form W P hJ t f) ⊆ centralRadii P :=
  fun _ ht => Classical.byContradiction fun hn => ht (zero_outside W P hJ hn S.ambient f)

/-- The exact correction to translation of a radius sum without a lower
support bound. -/
theorem shifted_sub {a : ℝ → ℂ} {b : ℂ} (h : HasSum a b) (δ : ℝ) :
    HasSum (fun t : ℝ≥0 => a (t.val + δ)) (b - ∑' r : Set.Iio δ, a r) := by
  have hlo := hasSum_subtype_iff_indicator (s := Set.Iio δ) (f := a) |>.mp
    (h.summable.subtype (Set.Iio δ)).hasSum
  have he := (Equiv.addRight δ).hasSum_iff.mpr (h.sub hlo)
  apply (hasSum_subtype_iff_indicator (s := Set.Ici (0 : ℝ)) (f := fun t => a (t + δ))).mpr
  refine he.congr_fun fun t => ?_
  by_cases ht : 0 ≤ t
  · have hn : ¬ t + δ < δ := not_lt_of_ge (le_add_of_nonneg_left ht)
    simp [Set.indicator, ht, hn]
  · have hn : t + δ < δ := add_lt_of_neg_left _ (lt_of_not_ge ht)
    simp [Set.indicator, ht, hn]

/-- Translation on the whole real line followed by restriction to nonnegative
radii. The hypothesis excludes loss of terms in the interval below the shift. -/
theorem shifted {a : ℝ → ℂ} {b : ℂ} (h : HasSum a b) (δ : ℝ)
    (hs : Function.support a ⊆ Set.Ici δ) :
    HasSum (fun t : ℝ≥0 => a (t.val + δ)) b := by
  have hs' : Function.support (a ∘ Equiv.addRight δ) ⊆ Set.Ici (0 : ℝ) := by
    intro t ht
    exact le_of_add_le_add_right ((zero_add δ).le.trans (show δ ≤ t + δ from hs ht))
  exact (hasSum_subtype_iff_of_support_subset hs').mpr ((Equiv.addRight δ).hasSum_iff.mpr h)

theorem hasSum_shifted (δ : ℝ) (hs : centralRadii P ⊆ Set.Ici δ) (f : L.Tests S.ambient) :
    HasSum (fun t : ℝ≥0 => form W P hJ (t.val + δ) f) (total W P hJ f) :=
  shifted (hasSum_form W P hJ f) δ ((support_form W P hJ f).trans hs)

end Langlands.Stabilization.Ordinary.Spectral.InvariantRadius
