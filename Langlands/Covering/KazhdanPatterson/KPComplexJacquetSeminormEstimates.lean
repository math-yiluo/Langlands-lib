import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFlatShift

/-!
# Estimates for the seminorm bound of the Jacquet integral

A bound for the Jacquet integral of a principal-series function by its supremum on `U(n+1)`,
uniform for parameters in a box, through the corners of the box; and the identity theorem for
holomorphic functions on a convex open subset of `ℂ^{n+1}`. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Topology
open MeasureTheory Filter Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberConvergence (sphericalMajorant)
open Langlands.Archimedean.ComplexPartialJacquet (IsStrictlyDominant)

variable {n : ℕ}

local notation "G" => Langlands.GeneralLinear (n + 1) ℂ
local notation "P" => Fin (n + 1) → ℂ

/-! ### Corners of a box of exponents -/

/-- The corner of the box `∏ [lo l, hi l]` selected by `b`, extended by `0`. -/
def corner (lo hi : ℕ → ℝ) (b : Fin (n + 1) → Bool) (l : ℕ) : ℝ :=
  if h : l < n + 1 then (if b ⟨l, h⟩ then hi l else lo l) else 0

theorem norm_sphericalMajorant_iwasawa (t : ℕ → ℝ) (a : Fin (n + 1) → ℂˣ)
    (u : upperUnipotent (n + 1) ℂ) {κ : G} (hκ : κ ∈ unitaryCompact ℂ (n + 1)) :
    ‖sphericalMajorant (n + 1) t (Iwasawa.diagonalUnits a * (u : G) * κ)‖ =
      ∏ l : Fin (n + 1), ‖(a l : ℂ)‖ ^
        (2 * (t l + (((n + 1 : ℕ) : ℝ) - 1) / 2 - (l : ℕ))) := by
  rw [normCov_sphericalMajorant t a u κ, sphericalMajorant_unitary' t hκ, norm_one, mul_one]

/-- The majorant of an exponent in a box is bounded by the sum of the majorants of the corners. -/
theorem norm_sphericalMajorant_le_corners {t lo hi : ℕ → ℝ}
    (hlo : ∀ l : Fin (n + 1), lo l ≤ t l) (hhi : ∀ l : Fin (n + 1), t l ≤ hi l) (x : G) :
    ‖sphericalMajorant (n + 1) t x‖ ≤
      ∑ b : Fin (n + 1) → Bool, ‖sphericalMajorant (n + 1) (corner lo hi b) x‖ := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  let b : Fin (n + 1) → Bool := fun l => decide (1 ≤ ‖(a l : ℂ)‖)
  refine le_trans ?_ (Finset.single_le_sum (f := fun b : Fin (n + 1) → Bool =>
    ‖sphericalMajorant (n + 1) (corner lo hi b) _‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ b))
  simp only [norm_sphericalMajorant_iwasawa _ a u hκ]
  refine Finset.prod_le_prod₀ (fun l _ => Real.rpow_nonneg (norm_nonneg _) _) fun l _ => ?_
  have hpos : 0 < ‖(a l : ℂ)‖ := norm_pos_iff.mpr (a l).ne_zero
  have hc : corner lo hi b l = if 1 ≤ ‖(a l : ℂ)‖ then hi l else lo l := by
    simp [corner, b, l.isLt]
  rw [hc]
  split_ifs with h
  · exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hhi l])
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (le_of_lt (not_le.mp h)) (by linarith [hlo l])

theorem isStrictlyDominant_corner {lo hi : ℕ → ℝ} (hlh : ∀ l, lo l ≤ hi l)
    (hgap : ∀ l, l < n → hi (l + 1) < lo l) (b : Fin (n + 1) → Bool) :
    IsStrictlyDominant (fun l => ((corner lo hi b l : ℝ) : ℂ)) n := by
  intro l hl
  have h1 : l + 1 < n + 1 := by omega
  have h2 : l < n + 1 := by omega
  simp only [Complex.ofReal_re, corner, h1, h2, dite_true]
  have := hgap l hl
  have := hlh l
  have := hlh (l + 1)
  split_ifs <;> linarith

/-! ### The Jacquet integral is bounded by the supremum on `U(n+1)` -/

theorem norm_jac_le (φ : (Coord (n + 1) → ℂ) → ℂ) :
    ‖jac φ‖ ≤ ∫ x, ‖φ x‖ ∂coordMeasure (n + 1) := by
  unfold jac
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [norm_mul, norm_phase, one_mul]

/-- **The Jacquet integral of a principal-series function** with exponent in a box is bounded by
its supremum on `U(n+1)` times the integral of the corner majorants. -/
theorem norm_jac_nPic_le {k : Fin (n + 1) → ℤ} {s : P} {h : G → ℂ}
    (hh : h ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s)) {C : ℝ}
    (hC : ∀ κ ∈ unitaryCompact ℂ (n + 1), ‖h κ‖ ≤ C) {lo hi : ℕ → ℝ}
    (hlo : ∀ l : Fin (n + 1), lo l ≤ (s l).re) (hhi : ∀ l : Fin (n + 1), (s l).re ≤ hi l)
    (hlh : ∀ l, lo l ≤ hi l) (hgap : ∀ l, l < n → hi (l + 1) < lo l) :
    ‖jac (nPic h)‖ ≤ C * ∑ b : Fin (n + 1) → Bool,
      ∫ x, ‖nPic (sphericalMajorant (n + 1) (corner lo hi b)) x‖ ∂coordMeasure (n + 1) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (one_mem _))
  have hcov := normCov_of_mem_principalSeries (kpComplexCharacterFamily_isPhasePower k s) hh
  have hint : ∀ b : Fin (n + 1) → Bool,
      Integrable (fun x => ‖nPic (sphericalMajorant (n + 1) (corner lo hi b)) x‖)
        (coordMeasure (n + 1)) := fun b =>
    (integrable_nPic_sphericalMajorant _ (isStrictlyDominant_corner hlh hgap b)).norm
  refine (norm_jac_le _).trans ?_
  rw [← integral_finsetSum _ fun b _ => hint b, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    ((integrable_finsetSum _ fun b _ => hint b).const_mul C) (Eventually.of_forall fun x => ?_)
  have h1 := norm_le_sphericalMajorant_of_normCov hcov hC (weylLong (n + 1) ℂ * unip x)
  have h2 := norm_sphericalMajorant_le_corners (t := fun l => (kpExponent s l).re) (lo := lo)
    (hi := hi) (fun l => by simpa [kpExponent, l.isLt] using hlo l)
    (fun l => by simpa [kpExponent, l.isLt] using hhi l) (weylLong (n + 1) ℂ * unip x)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)

/-! ### The identity theorem on a convex open set -/

theorem eqOn_of_differentiableOn_convex {V : Set P} (hV : IsOpen V) (hVc : Convex ℝ V)
    {f g : P → ℂ} (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) {p : P}
    (hp : p ∈ V) (hfg : f =ᶠ[𝓝 p] g) : EqOn f g V := by
  intro q hq
  let line : ℂ → P := fun z => p + z • (q - p)
  have hL : Differentiable ℂ line := (differentiable_id.smul_const (q - p)).const_add p
  have hL₀ : line 0 = p := by simp [line]
  have hL₁ : line 1 = q := by simp [line]
  let T : Set ℂ := line ⁻¹' V
  have hT : IsOpen T := hV.preimage hL.continuous
  have hTc : Convex ℝ T := by
    intro z₁ h₁ z₂ h₂ a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have heq : line (a • z₁ + b • z₂) = a • line z₁ + b • line z₂ := by
      funext i
      simp only [line, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (-(p i)) * hab'
    show line (a • z₁ + b • z₂) ∈ V
    rw [heq]
    exact hVc h₁ h₂ ha hb hab
  have hmaps : MapsTo line T V := fun z hz => hz
  have hfa : AnalyticOnNhd ℂ (f ∘ line) T :=
    (hf.comp hL.differentiableOn hmaps).analyticOnNhd hT
  have hga : AnalyticOnNhd ℂ (g ∘ line) T :=
    (hg.comp hL.differentiableOn hmaps).analyticOnNhd hT
  have h0 : (0 : ℂ) ∈ T := by show line 0 ∈ V; rw [hL₀]; exact hp
  have h1 : (1 : ℂ) ∈ T := by show line 1 ∈ V; rw [hL₁]; exact hq
  have hev : (f ∘ line) =ᶠ[𝓝 (0 : ℂ)] (g ∘ line) := by
    have ht : Tendsto line (𝓝 0) (𝓝 p) := by
      rw [← hL₀]; exact hL.continuous.tendsto 0
    exact hfg.comp_tendsto ht
  have h := hfa.eqOn_of_preconnected_of_eventuallyEq hga hTc.isPreconnected h0 hev h1
  simpa only [Function.comp_apply, hL₁] using h

/-! ### Finite sums over lists -/

theorem differentiableOn_list_sum {α : Type*} {V : Set P} (l : List α) (f : α → P → ℂ)
    (hf : ∀ a ∈ l, DifferentiableOn ℂ (f a) V) :
    DifferentiableOn ℂ (fun s => (l.map fun a => f a s).sum) V := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

theorem norm_list_sum_le {α : Type*} (l : List α) (f : α → ℂ) (g : α → ℝ)
    (h : ∀ a ∈ l, ‖f a‖ ≤ g a) : ‖(l.map f).sum‖ ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb)))

end Langlands.KazhdanPatterson.SeminormBound
