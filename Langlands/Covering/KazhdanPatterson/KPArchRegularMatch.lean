import Langlands.Covering.KazhdanPatterson.KPArchSplitMatch
import Langlands.Covering.KazhdanPatterson.KPArchEllipticWeyl
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Local matching at regular powers at infinity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical Matrix.Norms.Operator Real
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField
open WeilHilbertSymbol _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Forms
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

/-- A diagonal form with distinct powered eigenvalues. -/
def HasSplitPower (n : ℕ) (g : G) : Prop :=
  ∃ (p : G) (a b : 𝕜ˣ), p⁻¹ * g * p = triangle a b 0 ∧ a ^ n ≠ b ^ n

private theorem conj_of_trace_det (g y : G) (hg : IsRegularSemisimple g)
    (ht : y.val.trace = g.val.trace) (hd : y.val.det = g.val.det) :
    ∃ p : G, p⁻¹ * g * p = y := by
  obtain ⟨q,hq⟩ := exists_matrix_conj_of_charpoly_eq_of_separable g.val y.val hg (by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd])
  exact ⟨q⁻¹, by rw [inv_inv]; exact Units.ext hq⟩

private theorem weyl_ne_regular (g : G) (hg : IsRegularSemisimple g) : weylDiscriminant g ≠ 0 := by
  have h := det_ordinaryWeylDifferential g hg
  exact h.2 ▸ h.1.ne_zero

theorem hasSplitPower_of_sqrt {g : G} (hg : IsRegularSemisimple (g ^ n)) (r : 𝕜)
    (hr : r ^ 2 = g.val.trace ^ 2 - 4 * g.val.det) : HasSplitPower n g := by
  let a := (g.val.trace + r) / 2
  let b := (g.val.trace - r) / 2
  have ht : a + b = g.val.trace := by unfold a b; ring
  have hd : a * b = g.val.det := by unfold a b; linear_combination -hr / 4
  have hn : a * b ≠ 0 := hd.symm ▸ Matrix.GeneralLinearGroup.det_ne_zero g
  let A := Units.mk0 a (left_ne_zero_of_mul hn)
  let B := Units.mk0 b (right_ne_zero_of_mul hn)
  obtain ⟨p,hp⟩ := conj_of_trace_det g (triangle A B 0) (kpRegular_of_regular_pow hg)
    (by simpa [A, B, triangle_val, Matrix.trace, Fin.sum_univ_two] using ht)
    (by simpa [A, B, triangle_val, Matrix.det_fin_two] using hd)
  refine ⟨p,A,B,hp,fun h => weyl_ne_regular _ hg ?_⟩
  have he : p⁻¹ * g ^ n * p = triangle (B ^ n) (B ^ n) 0 := by
    rw [show triangle (B ^ n) (B ^ n) 0 = triangle (A ^ n) (B ^ n) 0 by rw [h], ← triangle_zero_pow, ← hp]
    simpa only [inv_inv] using (conj_pow (a := p⁻¹) (b := g) (i := n)).symm
  have hw := sqrt_weyl_split (g ^ n) p he 1
  simpa [splitScale, Real.sqrt_eq_zero (norm_nonneg _)] using hw

theorem complex_hasSplitPower {g : GeneralLinear 2 ℂ} (hg : IsRegularSemisimple (g ^ n)) :
    HasSplitPower n g := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (g.val.trace ^ 2 - 4 * g.val.det) zero_lt_two
  exact hasSplitPower_of_sqrt hg r hr

theorem real_split_or_elliptic {g : GeneralLinear 2 ℝ} (hg : IsRegularSemisimple (g ^ n)) :
    HasSplitPower n g ∨ ∃ p : GeneralLinear 2 ℝ,
      IsComplexScalar (p⁻¹ * g * p) ∧ (p⁻¹ * g * p).val 0 1 ≠ 0 := by
  rcases le_or_gt 0 (g.val.trace ^ 2 - 4 * g.val.det) with h | h
  · exact Or.inl (hasSplitPower_of_sqrt hg _ (Real.sq_sqrt h))
  right
  let a := g.val.trace / 2
  let b := √(4 * g.val.det - g.val.trace ^ 2) / 2
  have hb : 0 < b := half_pos (Real.sqrt_pos.mpr (by linarith))
  have hd : (!![a,b;-b,a]).det = g.val.det := by
    rw [Matrix.det_fin_two]
    change a * a - b * -b = _
    unfold a b
    linear_combination Real.sq_sqrt (show 0 ≤ 4 * g.val.det - g.val.trace ^ 2 by linarith) / 4
  let y := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a,b;-b,a]
    (hd.symm ▸ Matrix.GeneralLinearGroup.det_ne_zero g)
  have hy : y.val = !![a,b;-b,a] := rfl
  obtain ⟨p,hp⟩ := conj_of_trace_det g y (kpRegular_of_regular_pow hg)
    (by simp [hy, Matrix.trace, Fin.sum_univ_two, a]) hd
  refine ⟨p,?_⟩
  rw [hp]
  simp [IsComplexScalar, hy, hb.ne']

end Forms

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => GeneralLinear 2 F
local notation "B" => baseChange K F 2
local notation "X" => GeneralLinear 2 K
open InfinitePlace.Completion

section Real
variable {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
  (hv : v.IsReal)
local notation "πR" => realProjection C hv

/-- The half-angle test matches the signed star coordinate at every regular square. -/
theorem real_regular_match (x : X) (ht : x.val.trace ≠ 0) (hx : IsRegularSemisimple (x ^ 2))
    (χ : (πR).ker →* ℂ) (f : GeneralLinear 2 ℝ → ℂ) (hf : Continuous f)
    (hs : ∀ (k l : Matrix.unitaryGroup (Fin 2) ℝ) g,
      f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    letI := C.topology w
    ∀ σ : PolarSection πR, kpTracePlaceMatch C.datum w x
      (kpTraceStarCoordinate C x w (kpRankTwoTraceSigns (by decide : Even 2) x ht w))
      (fun y => f (realLinearIso hv y)) (σ.transfer χ f) := by
  let := C.topology w
  intro σ
  have hg : IsRegularSemisimple (realLinearIso hv (B x) ^ 2) := by
    rw [← map_pow, ← map_pow]
    change (((x ^ 2).val.map (algebraMap K v.Completion)).map
      (ringEquivRealOfIsReal hv).toRingHom).charpoly.Separable
    rw [Matrix.charpoly_map, Matrix.charpoly_map]
    exact Polynomial.Separable.map (Polynomial.Separable.map hx)
  rcases real_split_or_elliptic hg with ⟨p,a,b,hp,hab⟩ | ⟨p,hp,hn⟩
  · exact real_split_match C hv x ht p a b hp hab χ f hf hs σ
  intro ν hν hi
  have ht' : realTrace (realLinearIso hv (B x)) ≠ 0 := by
    rw [realTrace_eq]
    exact mul_ne_zero (inv_ne_zero (radius_pos _).ne') (realImage_trace_ne_zero hv x ht)
  rw [realLinearIso_weyl hv, realLinearIso_weyl hv, Module.finrank_self, pow_one, pow_one,
    map_pow, map_pow, ← Complex.real_smul, ← Complex.real_smul,
    elliptic_square_orbital (realLinearIso hv) (B x) p hp hn ht' ν hi hf hs]
  congr 1
  symm
  apply integral_congr_ae
  filter_upwards with q
  let y := Quotient.out q
  have h := real_star_transfer C hv x ht χ f (sectionMap (C.datum.localCocycle w) y)⁻¹ σ
  rw [inv_inv, map_inv, inv_inv] at h
  refine h.trans ?_
  conv => rhs; rw [← Quotient.out_eq q]
  let e := realLinearIso hv
  change halfTransfer f ((e y)⁻¹ * e (B x) ^ 2 * e y) = halfTransfer f (e (y⁻¹ * B x * y) ^ 2)
  rw [map_mul, map_mul, map_inv]
  exact congrArg (halfTransfer f) (by simpa only [inv_inv] using
    (conj_pow (a := (e y)⁻¹) (b := e (B x)) (i := 2)).symm)
end Real

section Complex
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) (hv : v.IsComplex)
local notation "πC" => complexProjection C hv

/-- The radial transfer matches the complex star coordinate at every regular power. -/
theorem complex_regular_match (x : X) (hx : IsRegularSemisimple (x ^ n))
    (χ : (πC).ker →* ℂ) (f : GeneralLinear 2 ℂ → ℂ) (hf : Continuous f)
    (hs : ∀ (k l : Matrix.unitaryGroup (Fin 2) ℂ) g,
      f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (fun y => f (complexLinearIso hv y))
      (complexTransfer πC (complexLift C hv) (complexLift_proj C hv) χ n f) := by
  have hg : IsRegularSemisimple (complexLinearIso hv (B x) ^ n) := by
    rw [← map_pow, ← map_pow]
    change (((x ^ n).val.map (algebraMap K v.Completion)).map
      (ringEquivComplexOfIsComplex hv).toRingHom).charpoly.Separable
    rw [Matrix.charpoly_map, Matrix.charpoly_map]
    exact Polynomial.Separable.map (Polynomial.Separable.map hx)
  obtain ⟨p,a,b,hp,hab⟩ := complex_hasSplitPower hg
  exact complex_split_match C hv x p a b hp hab χ f hf hs
end Complex

end Langlands.KazhdanPatterson.KPArchRadial
