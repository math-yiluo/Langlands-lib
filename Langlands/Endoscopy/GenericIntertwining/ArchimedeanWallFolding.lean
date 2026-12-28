import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallShift

/-! # Character products for induced real Weil blocks on punctured neighborhoods -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.Archimedean ArchimedeanFactors RealKernel
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Filter Function Set
open scoped _root_.Topology Real

/-- The two opposite products seen at the two positions of a real induced block. -/
def splitDensity (k : ℕ) (p q : Fin 2) (z : ℂ) : ℂ :=
  realPair p (z + (k : ℂ) / 2) * realPair q (z - (k : ℂ) / 2)

/-- The four character crossings in a tensor product of two such blocks. -/
def tensorDensity (m n : ℕ) (p q r s : Fin 2) (z : ℂ) : ℂ :=
  splitDensity m (p + r) (q + r) (z + (n : ℂ) / 2) *
    splitDensity m (p + s) (q + s) (z - (n : ℂ) / 2)

private theorem realPair_spectrum (p : Fin 2) : ∃ S : WallSpectrum, S.density = realPair p := by
  let χ := RealJacquetFrobenius.charData p 0
  have hχ : χ.exponent = 0 := rfl
  refine ⟨signSpectrum 1 χ hχ, funext fun z => ?_⟩
  rw [signSpectrum_density]
  simp [χ, RealJacquetFrobenius.charData]

theorem realPair_meromorphic (p : Fin 2) (t : ℂ) : MeromorphicAt (realPair p) t := by
  obtain ⟨S, h⟩ := realPair_spectrum p
  rw [← h]
  exact S.density_meromorphic t

theorem splitDensity_meromorphic (k : ℕ) (p q : Fin 2) (t : ℂ) :
    MeromorphicAt (splitDensity k p q) t :=
  ((realPair_meromorphic p (t + (k : ℂ) / 2)).comp_analyticAt
    (g := fun z : ℂ => z + (k : ℂ) / 2) (by fun_prop)).mul
    ((realPair_meromorphic q (t - (k : ℂ) / 2)).comp_analyticAt
      (g := fun z : ℂ => z - (k : ℂ) / 2) (by fun_prop))

private theorem extend_nonreal {f g : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hg : MeromorphicOn g univ) (h : ∀ z : ℂ, z.im ≠ 0 → f z = g z) (t : ℂ) :
    f =ᶠ[𝓝[≠] t] g := by
  have hi : f =ᶠ[𝓝[≠] Complex.I] g := by
    have he := Complex.continuous_im.continuousAt.eventually_ne
      (show Complex.I.im ≠ 0 by simp)
    exact (he.filter_mono nhdsWithin_le_nhds).mono h
  exact eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <|
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ Complex.I) (mem_univ t)
      (meromorphicOrderAt_eq_top_iff.mpr (eventuallyEq_iff_sub.mp hi))

private theorem even_odd (t : ℂ) :
    (fun z => realPair 0 z * realPair 1 z) =ᶠ[𝓝[≠] t] inducedPair 0 := by
  obtain ⟨S, h⟩ := realPair_spectrum 0
  have he := S.density_ne t
  rw [h] at he
  filter_upwards [he] with z hz
  have hn : z ≠ 0 := by
    rintro rfl
    simp [realPair_even] at hz
  rw [realPair_even] at hz
  have hs : Complex.sin (π * z / 2) ≠ 0 := fun h => hz (by rw [h, zero_div, mul_zero])
  have hc : Complex.cos (π * z / 2) ≠ 0 := fun h => hz (by rw [h, div_zero, mul_zero])
  rw [realPair_even, realPair_odd hn, mul_mul_mul_comm, div_mul_div_cancel₀ hc,
    div_self hs, mul_one, inducedPair, Nat.cast_zero, zero_div, add_zero, add_zero, mul_comm]

theorem splitDensity_eq (k : ℕ) (p q : Fin 2) (h : (k + p.val + q.val) % 2 = 1) (t : ℂ) :
    splitDensity k p q =ᶠ[𝓝[≠] t] inducedPair k := by
  by_cases hk : k = 0
  · subst k
    fin_cases p <;> fin_cases q <;> norm_num at h
    · filter_upwards [even_odd t] with z hz
      simpa [splitDensity] using hz
    · filter_upwards [even_odd t] with z hz
      simpa [splitDensity, mul_comm] using hz
  exact extend_nonreal (fun z _ => splitDensity_meromorphic k p q z)
    (fun z _ => (show AnalyticAt ℂ (inducedPair k) z by unfold inducedPair; fun_prop).meromorphicAt)
    (realPair_mul_of_induced k (Nat.pos_of_ne_zero hk) p q h) t

theorem shift_punctured (a s : ℂ) (ha : a ≠ 0) (t : ℂ) :
    Tendsto (fun z => a * z + s) (𝓝[≠] t) (𝓝[≠] (a * t + s)) :=
  tendsto_nhdsWithin_iff.mpr ⟨((shift_entire a s ha).continuous.tendsto t).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hn he =>
      hn (show z = t from (shift a s ha).injective he)⟩

theorem tensorDensity_eq (m n : ℕ) (p q r s : Fin 2)
    (h : (m + p.val + q.val) % 2 = 1) (t : ℂ) :
    tensorDensity m n p q r s =ᶠ[𝓝[≠] t]
      fun z => inducedPair (m + n) z * inducedPair ((m : ℤ) - n).natAbs z := by
  by_cases hm : m = 0
  · subst m
    have he (a : Fin 2) := splitDensity_eq 0 (p+a) (q+a) (by simp only [Fin.val_add]; omega)
    have h₁ := (shift_punctured 1 ((n : ℂ) / 2) one_ne_zero t).eventually (he r _)
    have h₂ := (shift_punctured 1 (-((n : ℂ) / 2)) one_ne_zero t).eventually (he s _)
    simp only [one_mul, ← sub_eq_add_neg] at h₁ h₂
    filter_upwards [h₁, h₂] with z hz hz'
    rw [tensorDensity, hz, hz']
    simp only [zero_add, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, inducedPair]
    ring
  apply extend_nonreal _ _ (realPair_tensor_of_induced m n (Nat.pos_of_ne_zero hm) p q r s h) t
  · intro z _
    exact ((splitDensity_meromorphic m (p+r) (q+r) (z + (n : ℂ) / 2)).comp_analyticAt
      (g := fun w : ℂ => w + (n : ℂ) / 2) (by fun_prop)).mul
      ((splitDensity_meromorphic m (p+s) (q+s) (z - (n : ℂ) / 2)).comp_analyticAt
        (g := fun w : ℂ => w - (n : ℂ) / 2) (by fun_prop))
  · intro z _
    apply AnalyticAt.meromorphicAt
    unfold inducedPair
    fun_prop

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
