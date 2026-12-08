import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationSeminormBoundStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetSeminormEstimates
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetPolynomialWeights

/-!
# Proof of the seminorm bound for the continued Jacquet integral of `GL_r(ℂ)`

Proof of `KPComplexJacquetContinuationSeminormBoundStatement`. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
open MeasureTheory Filter Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative)
open Langlands.NormalizedIntertwining.Archimedean.CompactWords
  (iteratedRightDerivative_mem_principalSeries)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberHolomorphic (chamber isOpen_chamber)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence (sphericalMajorant)

/-! ### Rank zero -/

theorem kpComplexCoordinateJacquetIntegral_zero (f : Langlands.GeneralLinear 0 ℂ → ℂ) :
    kpComplexCoordinateJacquetIntegral f = f 1 := by
  have : IsEmpty (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 0))) := ⟨fun p => p.1.1.elim0⟩
  have hone : ∀ g : Langlands.GeneralLinear 0 ℂ, g = 1 := fun g =>
    Units.ext (Matrix.ext fun i _ => i.elim0)
  unfold kpComplexCoordinateJacquetIntegral kpComplexCoordinateMeasure
  rw [Measure.pi_of_empty, integral_dirac, kpComplexCoordinateJacquetIntegrand, hone (_ * _),
    Finset.univ_eq_empty, Finset.sum_empty, AddChar.map_zero_eq_one, Circle.coe_one, map_one,
    one_mul]

theorem seminormBound_zero (k : Fin 0 → ℤ) (C : Set (Fin 0 → ℂ)) :
    ∃ (S : Finset (List (Matrix (Fin 0) (Fin 0) ℂ))) (Mb : ℝ),
      (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ F : (Fin 0 → ℂ) → Langlands.GeneralLinear 0 ℂ → ℂ, IsKPComplexFlatFamily k F →
        (∀ s, F s ∈ kFiniteFunctions (principalSeries ℂ 0 (kpComplexCharacterFamily k s))
          (unitaryCompact ℂ 0)) →
        ∀ c : (Fin 0 → ℂ) → ℂ, Differentiable ℂ c →
          (∀ s ∈ kpComplexDominantRegion 0, c s = kpComplexCoordinateJacquetIntegral (F s)) →
          ∀ B : ℝ, (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ 0,
              ‖iteratedRightDerivative ℂ D (F 0) κ‖ ≤ B) →
            ∀ s ∈ C, ‖c s‖ ≤ Mb * B := by
  refine ⟨{[]}, 1, by simp, fun F hF _ c _ hcJ B hB s _ => ?_⟩
  have hs : s ∈ kpComplexDominantRegion 0 := fun i => i.elim0
  rw [hcJ s hs, kpComplexCoordinateJacquetIntegral_zero, hF.2 s 0 1 (one_mem _), one_mul]
  exact hB [] (Finset.mem_singleton_self _) 1 (one_mem _)

/-! ### Positive rank -/

variable {n : ℕ}

local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "G" => Langlands.GeneralLinear (n + 1) ℂ
local notation "P" => Fin (n + 1) → ℂ

theorem isOpen_isDeep (L : ℝ) (Δ : P) : IsOpen {s : P | IsDeep L (s - Δ)} := by
  have h : {s : P | IsDeep L (s - Δ)} = ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
      {s : P | (j : ℕ) = i + 1 → L < ((s - Δ) i - (s - Δ) j).re} := by
    ext s
    simp [IsDeep]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : (j : ℕ) = i + 1
  · simp only [hij, true_implies]
    exact isOpen_lt continuous_const (by fun_prop)
  · simp only [hij, false_implies, ofPred_true]
    exact isOpen_univ

theorem convex_shifted_chamber (Δ : P) : Convex ℝ {s : P | s - Δ ∈ chamber n} := by
  intro x hx y hy a b ha hb hab
  simp only [chamber, mem_ofPred_eq] at hx hy ⊢
  intro i
  have hx' := hx i
  have hy' := hy i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.sub_re, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul] at hx' hy' ⊢
  have hD0 : (Δ i.castSucc).re = a * (Δ i.castSucc).re + b * (Δ i.castSucc).re := by
    rw [← add_mul, hab, one_mul]
  have hD1 : (Δ i.succ).re = a * (Δ i.succ).re + b * (Δ i.succ).re := by
    rw [← add_mul, hab, one_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_lt_mul_of_pos_left hx' ha', mul_le_mul_of_nonneg_left hy'.le hb]
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith

theorem seminormBound_succ (k : Fin (n + 1) → ℤ) (C : Set P) (hC : IsCompact C) :
    ∃ (S : Finset (List M)) (Mb : ℝ), (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ F : P → G → ℂ, IsKPComplexFlatFamily k F →
        (∀ s, F s ∈ kFiniteFunctions (principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
          (unitaryCompact ℂ (n + 1))) →
        ∀ c : P → ℂ, Differentiable ℂ c →
          (∀ s ∈ kpComplexDominantRegion (n + 1), c s = kpComplexCoordinateJacquetIntegral (F s)) →
          ∀ B : ℝ, (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ (n + 1),
              ‖iteratedRightDerivative ℂ D (F 0) κ‖ ≤ B) →
            ∀ s ∈ C, ‖c s‖ ≤ Mb * B := by
  classical
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hsR : ∀ s ∈ C, ‖s‖ ≤ R₀ := fun s hs => (hR s hs).trans (le_max_left _ _)
  let m : ℕ := ⌈2 * R₀⌉₊ + 1
  have hm : 2 * R₀ < m := by
    have := Nat.le_ceil (2 * R₀)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  let Δ : P := shiftVec m
  have hΔre : ∀ j : Fin (n + 1), (Δ j).re = ((m * ((j : ℕ) + 1) : ℕ) : ℝ) := fun j => by
    simp only [Δ, shiftVec, Complex.natCast_re]
  obtain ⟨W, L, l, -, hd, hl⟩ := reachable_of_mem_polySpace k (shiftPoly_pow_mem (n := n) m)
  let R' : ℝ := R₀ + ‖Δ‖
  choose Sf Cf _ _ hSskew hSbd using fun Xs : List M => exists_compactWordBound_uniform k R' Xs
  have hA : ∀ wc : List M × (P → ℂ), ∃ A : ℝ, 0 ≤ A ∧ (wc ∈ l → ∀ s ∈ C, ‖wc.2 (s - Δ)‖ ≤ A) := by
    intro wc
    by_cases hwc : wc ∈ l
    · obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn
        ((hd wc hwc).continuous.comp (continuous_id.sub continuous_const)).continuousOn
      exact ⟨max A 0, le_max_right _ _, fun _ s hs => (hA s hs).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hwc⟩
  choose A hA0 hAb using hA
  let lo : ℕ → ℝ := fun j => -R₀ - ((m * (j + 1) : ℕ) : ℝ)
  let hi : ℕ → ℝ := fun j => R₀ - ((m * (j + 1) : ℕ) : ℝ)
  have hlh : ∀ j, lo j ≤ hi j := fun j => by simp only [lo, hi]; linarith
  have hgap : ∀ j, j < n → hi (j + 1) < lo j := fun j _ => by
    simp only [lo, hi]
    push_cast
    nlinarith
  let I₀ : ℝ := ∑ b : Fin (n + 1) → Bool,
    ∫ x, ‖nPic (sphericalMajorant (n + 1) (corner lo hi b)) x‖ ∂coordMeasure (n + 1)
  refine ⟨l.toFinset.biUnion fun wc => Sf wc.1, (l.map fun wc => A wc * (Cf wc.1 * I₀)).sum,
    ?_, ?_⟩
  · intro D hD X hX
    obtain ⟨wc, -, hD⟩ := Finset.mem_biUnion.mp hD
    exact hSskew wc.1 D hD X hX
  intro F hF _ c hc hcJ B hB s hs
  -- The identity theorem on the shifted chamber.
  let V : Set P := {s | s - Δ ∈ chamber n}
  have hVo : IsOpen V := isOpen_chamber.preimage (continuous_id.sub continuous_const)
  let g : P → ℂ := fun s => wordSum l (s - Δ) (F (s - Δ))
  have hg : DifferentiableOn ℂ g V := by
    apply differentiableOn_list_sum
    intro wc hwc
    refine ((hd wc hwc).comp (differentiable_id.sub_const Δ)).differentiableOn.mul ?_
    exact (differentiableOn_jac_word hF wc.1).comp (differentiable_id.sub_const Δ).differentiableOn
      fun s hs => hs
  let T : ℝ := |L| + 1
  have hT : L < T := by have := le_abs_self L; simp only [T]; linarith
  have hT0 : 0 < T := by positivity
  let p₀ : P := fun i => ((T * ((n : ℝ) - (i : ℕ)) : ℝ) : ℂ)
  have hp₀re : ∀ i : Fin (n + 1), (p₀ i).re = T * ((n : ℝ) - (i : ℕ)) := fun i => by
    simp only [p₀, Complex.ofReal_re]
  have hp₀V : p₀ ∈ V := by
    intro i
    simp only [Pi.sub_apply, Complex.sub_re, hp₀re, hΔre, Fin.val_succ, Fin.val_castSucc]
    push_cast
    nlinarith
  have hU₀ : c =ᶠ[𝓝 p₀] g := by
    have hopen : IsOpen ({s : P | s ∈ kpComplexDominantRegion (n + 1)} ∩
        {s : P | IsDeep L (s - Δ)}) := by
      refine IsOpen.inter ?_ (isOpen_isDeep L Δ)
      have h : {s : P | s ∈ kpComplexDominantRegion (n + 1)} = chamber n := by
        ext s
        exact mem_kpComplexDominantRegion_iff_chamber s
      rw [h]
      exact isOpen_chamber
    have hmem : p₀ ∈ {s : P | s ∈ kpComplexDominantRegion (n + 1)} ∩
        {s : P | IsDeep L (s - Δ)} := by
      refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
        rw [Complex.sub_re, hp₀re, hp₀re]
        nlinarith
      · have hij' : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast hij
        simp only [Pi.sub_apply, Complex.sub_re, hp₀re, hΔre]
        push_cast
        rw [hij']
        nlinarith
    filter_upwards [hopen.mem_nhds hmem] with s hs'
    obtain ⟨hsd, hsL⟩ := hs'
    rw [hcJ s hsd, kpComplexCoordinateJacquetIntegral_eq_jac]
    have h := hl (s - Δ) hsL (F (s - Δ)) (hF.1 _)
    beta_reduce at h
    show jac (nPic (F s)) = wordSum l (s - Δ) (F (s - Δ))
    rw [← h]
    congr 1
    funext x
    exact nPic_flat_shift hF m s x
  have heq := eqOn_of_differentiableOn_convex hVo (convex_shifted_chamber Δ) hc.differentiableOn
    hg hp₀V hU₀
  -- The bound at `s ∈ C`.
  have hsV : s ∈ V := by
    intro i
    have h1 := (Complex.abs_re_le_norm (s i.succ)).trans
      ((norm_le_pi_norm s i.succ).trans (hsR s hs))
    have h2 := (Complex.abs_re_le_norm (s i.castSucc)).trans
      ((norm_le_pi_norm s i.castSucc).trans (hsR s hs))
    rw [abs_le] at h1 h2
    simp only [Pi.sub_apply, Complex.sub_re, hΔre, Fin.val_succ, Fin.val_castSucc]
    push_cast
    nlinarith
  rw [heq hsV]
  show ‖wordSum l (s - Δ) (F (s - Δ))‖ ≤ _
  unfold wordSum
  rw [← List.sum_map_mul_right]
  refine norm_list_sum_le _ _ _ fun wc hwc => ?_
  have hnorm : ‖s - Δ‖ ≤ R' := (norm_sub_le s Δ).trans (by simp only [R']; linarith [hsR s hs])
  have hsup : ∀ κ ∈ unitaryCompact ℂ (n + 1),
      ‖iteratedRightDerivative ℂ wc.1 (F (s - Δ)) κ‖ ≤ Cf wc.1 * B := by
    refine hSbd wc.1 (s - Δ) hnorm (F (s - Δ)) (hF.1 _) B fun D hD κ hκ => ?_
    rw [iteratedRightDerivative_eqOn_unitary (hF.1 (s - Δ)).1 (hF.1 0).1
      (fun κ' hκ' => hF.2 _ 0 κ' hκ') D (hSskew wc.1 D hD) hκ]
    exact hB D (Finset.mem_biUnion.mpr ⟨wc, List.mem_toFinset.mpr hwc, hD⟩) κ hκ
  have hbox : ∀ j : Fin (n + 1), lo j ≤ ((s - Δ) j).re ∧ ((s - Δ) j).re ≤ hi j := by
    intro j
    have h1 := (Complex.abs_re_le_norm (s j)).trans ((norm_le_pi_norm s j).trans (hsR s hs))
    rw [abs_le] at h1
    simp only [lo, hi, Pi.sub_apply, Complex.sub_re, hΔre]
    constructor <;> linarith [h1.1, h1.2]
  have hjac := norm_jac_nPic_le (iteratedRightDerivative_mem_principalSeries (hF.1 (s - Δ)) wc.1)
    hsup (fun j => (hbox j).1) (fun j => (hbox j).2) hlh hgap
  rw [norm_mul]
  calc ‖wc.2 (s - Δ)‖ * ‖jac (nPic (iteratedRightDerivative ℂ wc.1 (F (s - Δ))))‖
      ≤ A wc * (Cf wc.1 * B * I₀) :=
        mul_le_mul (hAb wc hwc s hs) hjac (norm_nonneg _) (hA0 wc)
    _ = A wc * (Cf wc.1 * I₀) * B := by ring

end Langlands.KazhdanPatterson.SeminormBound

namespace Langlands.KazhdanPatterson

/-- **The seminorm bound for the continued Jacquet integral of `GL_r(ℂ)`.** -/
theorem kpComplexJacquetContinuationSeminormBound :
    KPComplexJacquetContinuationSeminormBoundStatement := by
  intro r k C hC
  cases r with
  | zero => exact SeminormBound.seminormBound_zero k C
  | succ n => exact SeminormBound.seminormBound_succ k C hC

end Langlands.KazhdanPatterson
