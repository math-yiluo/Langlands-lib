import Langlands.Geometry.FormalGroup.CartierSeriesWeights

/-! # Vanishing of weighted sums of series evaluations over field extensions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierDual
open WittCovector CartierSeries CartierSeries.Diagonal
open WittVector (teichmuller)
universe u v
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {K : Type u} [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
  [Algebra k (C p K)] [IsScalarTower k K (C p K)]
  (e : C p k →ₐ[k] C p K)
  (he : ∀ z q, CartierSeries.coeff (e z) q = algebraMap k K (CartierSeries.coeff z q))
  (r : ℕ → K) (hr : ∀ i, r (i+1)^p = r i)

/-- Extend coefficients and then scale the formal parameter by a compatible root system. -/
def weightedExtension : C p k →ₐ[k] C p K :=
  ((scale (Weight.ofRoots p r hr)).restrictScalars k).comp e

omit [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p] in
include he in
theorem weightedExtension_coeff (z : C p k) (q : ℚ) :
    CartierSeries.coeff (weightedExtension e r hr z) q =
      (Weight.ofRoots p r hr).val q * algebraMap k K (CartierSeries.coeff z q) := by
  change CartierSeries.coeff (scale _ (e z)) _ = _
  rw [coeff_scale, he]

omit [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p] in
include he in
theorem weightedExtension_term (i : ℕ) (a : k) :
    weightedExtension e r hr (term p i a) = term p i (r i * algebraMap k K a) := by
  apply CartierSeries.ext
  intro q
  rw [weightedExtension_coeff e he, coeff_term, coeff_term]
  split
  · subst q
    have hv : (Weight.ofRoots p r hr).val (exponent p i) = r i ^ (1 : ℕ) :=
      Weight.ofRoots_val r hr (exponent_pos p i).le (by simpa using exponent_spec p i)
    rw [hv, pow_one]
  · rw [map_zero, mul_zero]

variable {d : ℕ} (s : Fin d → ℕ → K) (hs : ∀ t i, s t (i+1)^p = s t i)
  (hz : ∀ i, (∑ t, teichmuller p (s t i)) = 0)
local notation "f" => fun t => weightedExtension e (s t) (hs t)

omit [PerfectRing K p] in
include he hz in
private theorem norm_lift (i j : ℕ) (hij : i = 0 ∨ j = 0) (z : EventuallyZero p k k) :
    (∑ t, Full.map (f t) (lift i j z)) = 0 := by
  obtain ⟨m, hm⟩ := coeff_eventuallyZero p k k z
  obtain ⟨w, rfl⟩ := exists_window z hm
  let a := WittVector.map (algebraMap k (C p K)) w * teichmuller p (term p (i+m) (1 : K))
  have heq (t : Fin d) : Full.map (f t) (lift i j (Diagonal.window m w)) =
      reverseWindow k (j+m) (a * WittVector.map (algebraMap K (C p K))
        (teichmuller p (s t (i+m)))) := by
    rw [lift_window i j hij, map_reverseWindow, map_mul (WittVector.map _),
      WittVector.map_teichmuller, WittVector.map_teichmuller]
    have hew : WittVector.map (f t).toRingHom (WittVector.map (algebraMap k (C p k)) w) =
        WittVector.map (algebraMap k (C p K)) w := by
      ext1 l
      rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
      exact (f t).commutes _
    change reverseWindow k _ (_ * teichmuller p (f t (term p (i+m) 1))) = _
    rw [hew, weightedExtension_term e he, map_one, mul_one,
      term_factor p _ (s t (i+m)), map_mul (teichmuller p), ← mul_assoc]
  simp_rw [heq]
  rw [← map_sum, ← Finset.mul_sum, ← map_sum, hz, map_zero, mul_zero, map_zero]

local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "E" => EventuallyZero p k k
local notation "CW" => Full p (C p k)
variable {M : Type v} [AddCommGroup M] [Module (WittVector p k) M]
local notation "D" => (M →ₗ[W] E)
variable (F : M →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] M)
  (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M)
  (h : ∀ x, F (V x) = p • x) (h' : ∀ x, V (F x) = p • x)
variable (hw : WittSumsStatement p k) (ht : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
local notation "g" => seriesEval F V h h' hw ht
variable (hwK : WittSumsStatement p K)

include he hwK in
private theorem converges_weighted (u : D) (x : M) :
    Converges (fun n => Full.map (weightedExtension e r hr) (partialEval F V u x n))
      (Full.map (weightedExtension e r hr) (g u x)) := by
  obtain ⟨m, hm⟩ := ht x
  have ha : Cut (entry p k F V u x) m := entry_vanish p k F V h h' u x m hm
  let b := fun i j => r i * algebraMap k K (entry p k F V u x i j)
  have hb : Cut b m := by
    intro i j hi hj
    simp only [b, ha i j hi hj, map_zero, mul_zero]
  let L := Full.map (weightedExtension e r hr)
  have hray (i j : ℕ) : ray p b m i j = L (summand F V u x i j) := by
    apply Full.ext
    intro l
    rw [ray_coeff p hb, Full.map_coeff, summand_coeff F V h]
    split
    · exact (weightedExtension_term e he r hr _ _).symm
    · exact (map_zero _).symm
  obtain ⟨y, hy⟩ := horizontal_converges p hwK hb
  obtain ⟨z, hz'⟩ := vertical_converges p b m
  have hc : Converges (fun n => L (partialEval F V u x n)) (y+z) := by
    simpa only [horizontal, vertical, hray, partialEval, map_add, map_sum] using hy.add hz'
  suffices y+z = L (g u x) by rw [this] at hc; exact hc
  apply Full.ext
  intro j
  apply CartierSeries.ext
  intro q
  obtain ⟨i, hi⟩ := hc.eventually j q
  obtain ⟨l, hl⟩ := (seriesEval_converges F V h h' hw ht u x).eventually j q
  rw [← hi (i+l) (by omega), Full.map_coeff, Full.map_coeff, weightedExtension_coeff e he,
    weightedExtension_coeff e he, hl _ (by omega)]

include he hz hwK in
theorem seriesEval_norm (u : D) (x : M) : (∑ t, Full.map (f t) (g u x)) = 0 := by
  have hc : Converges (fun n => ∑ t, Full.map (f t) (partialEval F V u x n))
      (∑ t, Full.map (f t) (g u x)) := by
    choose z hz₁ hz₂ using (fun t => show ∃ z : Full p (Family p K),
      (∀ n, Full.map (CartierSeries.evaluate p K n) z = Full.map (f t) (partialEval F V u x n)) ∧
        Full.map (limit p K) z = Full.map (f t) (g u x) from
        converges_weighted e he (s t) (hs t) F V h h' hw ht hwK u x)
    exact ⟨∑ t, z t, fun n => by rw [map_sum]; simp only [hz₁], by rw [map_sum]; simp only [hz₂]⟩
  have hv (n : ℕ) : (∑ t, Full.map (f t) (partialEval F V u x n)) = 0 := by
    simp only [partialEval, map_add, map_sum, Finset.sum_add_distrib, summand]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
    simp only [norm_lift e he s hs hz _ 0 (Or.inr rfl), norm_lift e he s hs hz 0 _ (Or.inl rfl),
      Finset.sum_const_zero, add_zero]
  apply Full.ext
  intro j
  apply CartierSeries.ext
  intro q
  obtain ⟨N, hN⟩ := hc.eventually j q
  rw [← hN N le_rfl, hv]

end Langlands.DieudonneCovectors.CartierDual
