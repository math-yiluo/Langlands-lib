import Langlands.Covering.KazhdanPatterson.KPRankTwoTameOutside

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open Langlands.Global Langlands.Unramified RankTwoMoments KPSphericalCuspidalFamily
open scoped ComplexConjugate

variable {A : Type}

/-- The standard tests, with a star on each negative determinant letter. -/
def tameLetters (l : List (A × ℕ × ℤ)) : List (A × Fin 3 × Bool) :=
  l.flatMap fun a => List.replicate a.2.1 (a.1, 1, false) ++
    List.replicate a.2.2.natAbs (a.1, 2, decide (a.2.2 < 0))

/-- Remove the residue factors in the first Hecke scalar. -/
def tameScale (q : A → ℕ) (l : List (A × ℕ × ℤ)) : ℂ :=
  (l.map fun a => ((Real.sqrt (q a.1) : ℂ)⁻¹) ^ a.2.1).prod

private theorem starDet_power {z : Pair} (h : Hermitian z) (k : ℤ) :
    (if decide (k < 0) then conj (det z) else det z) ^ k.natAbs = det z ^ k := by
  have he : conj (det z) = (det z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h.1]
    norm_num
  cases k with
  | ofNat m => simp
  | negSucc m => simp [he, zpow_negSucc]

variable {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}

theorem tameScale_mul_letters {q : W → ℕ} (hq : ∀ w, 0 < q w)
    {u : W → Eigenvalues 2} {z : W → Pair}
    (hz : ∀ w, RankTwoTameScalars (CompletionPadic.padicField w.val) (u w) (q w) (z w)) (l : List (W × ℕ × ℤ)) :
    tameScale q l * ((tameLetters l).map (heckeLetters (r := 1) u)).prod = word l z := by
  induction l with
  | nil => simp [tameScale, tameLetters, word]
  | cons a l ih =>
    obtain ⟨w, m, k⟩ := a
    have hn : (Real.sqrt (q w) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hq w : (0 : ℝ) < q w)).ne'
    have he : ((Real.sqrt (q w) : ℂ)⁻¹) ^ m *
        (heckeLetters (r := 1) u (w, 1, false)) ^ m = RankTwoMoments.trace (z w) ^ m := by
      rw [← mul_pow]
      change (_ * standardHeckeScalar (CompletionPadic.padicField w.val) (u w) 1) ^ m = _
      rw [(hz w).2.1, inv_mul_cancel_left₀ hn]
    have hd : (heckeLetters (r := 1) u (w, 2, decide (k < 0))) ^ k.natAbs = det (z w) ^ k := by
      unfold heckeLetters
      simp only [(hz w).2.2]
      exact starDet_power (hz w).1 k
    unfold tameScale tameLetters word at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_replicate,
      List.prod_append, List.prod_cons, List.prod_replicate]
    rw [← ih, ← he, ← hd]
    ring

theorem hasSum_tameWords {q : W → ℕ} (hq : ∀ w, 0 < q w)
    {I : Type} {s : Set I} {c : I → ℂ} (hs : Function.support c ⊆ s)
    {u : I → W → Eigenvalues 2} {z : s → W → Pair}
    (hz : ∀ i w, RankTwoTameScalars (CompletionPadic.padicField w.val) (u i.val w) (q w) (z i w))
    (l : List (W × ℕ × ℤ)) {t : ℂ}
    (ht : HasSum (fun i => c i * ((tameLetters l).map (heckeLetters (r := 1) (u i))).prod) t) :
    HasSum (fun i : s => word l (z i) * c i.val) (tameScale q l * t) := by
  have hsub : Function.support (fun i => c i * ((tameLetters l).map
      (heckeLetters (r := 1) (u i))).prod) ⊆ s := by
    intro i hi
    apply hs
    exact fun h => hi (by simp [h])
  refine (((hasSum_subtype_iff_of_support_subset hsub).mpr ht).mul_left (tameScale q l)).congr_fun
    fun i => ?_
  simp only [Function.comp_apply]
  rw [← tameScale_mul_letters hq (hz i)]
  ring

end Langlands.KazhdanPatterson.KPTraceCoverData
