import Langlands.LinearAlgebra.GMFamilySplittingDisplacement
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! # The extreme pairs of Levi subgroups in geometric splitting -/

noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
open Langlands.GMFamily

namespace Langlands.Stabilization.Geometric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The two-block sum with Arthur's real splitting coefficient. The function
`B` can include a correction for the stable coefficient. -/
def geometricSplit (R : Finset E) (a : Submodule ℝ E)
    (B : Submodule ℝ E → Submodule ℝ E → ℂ) : ℂ :=
  ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) * B L K

theorem dCoeff_swap (L K : Submodule ℝ E) : dCoeff R a L K = dCoeff R a K L := by
  unfold dCoeff measureFactor
  rw [Nat.add_comm, RootRestriction.gramVolume_sum_swap]

/-- In a nonzero pair with first factor `G`, the second factor must be `M`. -/
theorem right_eq_self_of_dCoeff_ne_zero (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {K : Submodule ℝ E} (hK : K ∈ leviSpaces R a) (hd : dCoeff R a (centralSpace R) K ≠ 0) :
    K = a := by
  obtain ⟨hle, hflat⟩ := (mem_leviSpaces_iff hR ha K).mp hK
  have hk : a ⊓ Kᗮ ≤ a ⊓ (centralSpace R)ᗮ :=
    inf_le_inf_left _ (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hflat))
  have hdis := ((measureFactor_ne_zero_iff le_rfl hk).mp hd).1
  have hzero : a ⊓ Kᗮ = ⊥ := eq_bot_iff.mpr (hdis hk le_rfl)
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  rwa [inf_comm, hzero, sup_bot_eq] at h

variable (hR : IsRootSet R) (ha : IsLeviSpace R a) (hp : a ≠ centralSpace R)

include hR ha hp in
theorem geometricSplit_extremes (B : Submodule ℝ E → Submodule ℝ E → ℂ)
    (hB : ∀ L ∈ leviSpaces R a, ∀ K ∈ leviSpaces R a,
      L ≠ centralSpace R → K ≠ centralSpace R → dCoeff R a L K ≠ 0 → B L K = 0) :
    geometricSplit R a B = B (centralSpace R) a + B a (centralSpace R) := by
  have hg := centralSpace_mem_leviSpaces hR ha
  have hm := self_mem_leviSpaces hR ha
  have hd : dCoeff R a (centralSpace R) a = 1 := dCoeff_centralSpace_self
  have hrow : ∀ L ∈ (leviSpaces R a).erase (centralSpace R),
      (∑ K ∈ leviSpaces R a, (dCoeff R a L K : ℂ) * B L K) =
        (dCoeff R a L (centralSpace R) : ℂ) * B L (centralSpace R) := by
    intro L hL
    apply Finset.sum_eq_single_of_mem _ hg
    intro K hK hn
    by_cases h : dCoeff R a L K = 0
    · simp [h]
    rw [hB L (Finset.mem_erase.mp hL).2 K hK (Finset.mem_erase.mp hL).1 hn h, mul_zero]
  unfold geometricSplit
  rw [← Finset.add_sum_erase _ _ hg, Finset.sum_congr rfl hrow]
  congr 1
  · rw [Finset.sum_eq_single_of_mem a hm, hd, Complex.ofReal_one, one_mul]
    intro K hK hn
    have h : dCoeff R a (centralSpace R) K = 0 := by
      by_contra he
      exact hn (right_eq_self_of_dCoeff_ne_zero hR ha hK he)
    simp [h]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_erase.mpr ⟨hp, hm⟩), dCoeff_swap, hd,
      Complex.ofReal_one, one_mul]
    intro L hL hn
    rw [dCoeff_swap]
    have h : dCoeff R a (centralSpace R) L = 0 := by
      by_contra he
      exact hn (right_eq_self_of_dCoeff_ne_zero hR ha (Finset.mem_erase.mp hL).2 he)
    simp [h]

include hR ha hp in
/-- Compare (6.2) with (4.6), using equality at the proper ambient groups. -/
theorem geometricSplit_sub (P Q P' Q' : Submodule ℝ E → ℂ)
    (hP : ∀ L ∈ leviSpaces R a, L ≠ centralSpace R → P' L = P L)
    (hQ : ∀ K ∈ leviSpaces R a, K ≠ centralSpace R → Q' K = Q K) :
    geometricSplit R a (fun L K => P' L * Q' K) - geometricSplit R a (fun L K => P L * Q K) =
      (P' (centralSpace R) - P (centralSpace R)) * Q a +
        P a * (Q' (centralSpace R) - Q (centralSpace R)) := by
  have e : geometricSplit R a (fun L K => P' L * Q' K) -
      geometricSplit R a (fun L K => P L * Q K) =
      geometricSplit R a (fun L K => P' L * Q' K - P L * Q K) := by
    simp only [geometricSplit, mul_sub, Finset.sum_sub_distrib]
  rw [e, geometricSplit_extremes hR ha hp]
  · rw [hP a (self_mem_leviSpaces hR ha) hp, hQ a (self_mem_leviSpaces hR ha) hp,
      sub_mul, mul_sub]
  · intro L hL K hK hn hn' _
    rw [hP L hL hn, hQ K hK hn', sub_self]

include hR ha hp in
/-- In (6.3), the denominator is the order of the quotient of dual centres.
An unstable block kills all its proper-Levi terms. -/
theorem geometricSplit_stable (P Q : Submodule ℝ E → ℂ) (n : Submodule ℝ E → Submodule ℝ E → ℕ)
    (hl : n (centralSpace R) a = 1) (hr : n a (centralSpace R) = 1)
    (hu : (∀ L ∈ leviSpaces R a, L ≠ centralSpace R → P L = 0) ∨
      (∀ K ∈ leviSpaces R a, K ≠ centralSpace R → Q K = 0)) :
    geometricSplit R a (fun L K => (n L K : ℂ)⁻¹ * P L * Q K) =
      P (centralSpace R) * Q a + P a * Q (centralSpace R) := by
  rw [geometricSplit_extremes hR ha hp]
  · simp [hl, hr]
  · intro L hL K hK hn hn' _
    rcases hu with h | h
    · rw [h L hL hn, mul_zero, zero_mul]
    · rw [h K hK hn', mul_zero]

/-- The coefficient of the whole ambient group in a descent with nonzero
kernel vanishes, since the two summands of the addition map intersect. -/
theorem measureFactor_full_zero {U V : Submodule ℝ E} (hle : U ≤ V) (hne : U ≠ ⊥) :
    measureFactor U V V = 0 := by
  by_contra h
  exact hne (eq_bot_iff.mpr (((measureFactor_ne_zero_iff hle le_rfl).mp h).1 le_rfl hle))

theorem dDescent_full_zero {z b : Submodule ℝ E} (hza : z ≤ a) (hne : b ⊓ aᗮ ≠ ⊥) :
    dDescent a z b z = 0 :=
  measureFactor_full_zero (inf_le_inf_left b (Submodule.orthogonal_le hza)) hne

end Langlands.Stabilization.Geometric
