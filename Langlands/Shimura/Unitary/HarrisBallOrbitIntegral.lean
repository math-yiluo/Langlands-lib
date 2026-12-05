import Langlands.Shimura.Unitary.HarrisBallMeasure
import Langlands.MeasureTheory.Group.OrbitIntegralComparison

/-! # Orbit integrals of groups acting on the negative-line ball

Let a group `H` with a left- and right-invariant measure `μ` map to the matrices preserving
the signature form `signatureMatrix (r + 1) r` by a homomorphism `m`, so that `H` acts on the
ball `|z|² < 1` of `ℂ^r` by fractional linear maps, transitively. Then the integral over `H`
of `ψ(m(g)⁻¹ · 0)` is a constant multiple of the integral of `ψ` against the invariant measure
`ballMeasure r` (`lintegral_ballOrbit_inv_eq`). The constant `ballOrbitConstant μ m` is finite
when `μ` is finite on compact sets and the set of `g` moving the origin into the closed ball
`|z|² ≤ 1/4` is compact (`ballOrbitConstant_lt_top`). Every entry of a form-preserving matrix moving the origin into
that closed ball has absolute value squared at most `4/3` (`normSq_le_of_mem_ballQuarterSet`),
which is the estimate behind such compactness. -/

noncomputable section

open Matrix MeasureTheory

open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "N" => (Fin (r + 1) → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "last" => Fin.last r

/-! ### The closed ball of radius `1/2` -/

/-- The closed ball `|z|² ≤ 1/4` in `ℂ^r`. -/
def ballQuarterSet (r : ℕ) : Set (Fin r → ℂ) := {z | harrisBallNormSq z ≤ 1 / 4}

theorem ballQuarterSet_subset : ballQuarterSet r ⊆ harrisNegativeBallSet r := fun z hz =>
  (mem_harrisNegativeBallSet_iff z).mpr (lt_of_le_of_lt hz (by norm_num))

theorem isClosed_ballQuarterSet : IsClosed (ballQuarterSet r) :=
  isClosed_le continuous_harrisBallNormSq continuous_const

theorem normSq_le_ballNormSq (z : V) (i : Fin r) : Complex.normSq (z i) ≤ harrisBallNormSq z :=
  Finset.single_le_sum (f := fun i => Complex.normSq (z i))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem isCompact_ballQuarterSet : IsCompact (ballQuarterSet r) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_ballQuarterSet ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 := normSq_le_ballNormSq z i
  have hz' : harrisBallNormSq z ≤ 1 / 4 := hz
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (z i)]

theorem ballMeasure_ballQuarterSet_pos : 0 < ballMeasure r (ballQuarterSet r) := by
  have hU : IsOpen {z : V | harrisBallNormSq z < 1 / 4} :=
    isOpen_lt continuous_harrisBallNormSq continuous_const
  have h0 : (0 : V) ∈ {z : V | harrisBallNormSq z < 1 / 4} := by
    simp only [Set.mem_ofPred_eq, harrisBallNormSq, Pi.zero_apply, map_zero, Finset.sum_const_zero]
    norm_num
  refine lt_of_lt_of_le (ballMeasure_pos_of_isOpen hU ⟨0, h0⟩ fun z hz => ?_)
    (measure_mono fun z (hz : z ∈ {z : V | harrisBallNormSq z < 1 / 4}) =>
      (le_of_lt hz : harrisBallNormSq z ≤ 1 / 4))
  exact (mem_harrisNegativeBallSet_iff z).mpr (lt_trans hz (by norm_num))

theorem ballMeasure_ballQuarterSet_lt_top : ballMeasure r (ballQuarterSet r) < ⊤ :=
  ballMeasure_lt_top_of_isCompact isCompact_ballQuarterSet ballQuarterSet_subset

/-! ### Orbit integrals -/

section Orbit

variable {H : Type*} [Group H] [MeasurableSpace H]

/-- The constant relating orbit integrals over `H` to integrals over the ball:
the measure of the set of `g` with `m(g) · 0` in the closed ball `|z|² ≤ 1/4`, divided by the
invariant measure of that ball. -/
def ballOrbitConstant (μ : Measure H) (m : H →* Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    ℝ≥0∞ :=
  μ {g | harrisBallCoordinates (m g, 0) ∈ ballQuarterSet r} / ballMeasure r (ballQuarterSet r)

omit [MeasurableSpace H] in
/-- A homomorphism into matrices sends inverses to matrix inverses. -/
theorem map_inv_eq_matrix_inv (m : H →* A) (g : H) : m g⁻¹ = (m g)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm

theorem measurable_ballOrbitAction (m : H →* A) (hmeas : ∀ i j, Measurable fun g => m g i j) :
    Measurable fun p : H × V => harrisBallCoordinates (m p.1, p.2) := by
  have hcol : Continuous fun z : V => ballColumn z := by
    unfold ballColumn
    fun_prop
  have hc : ∀ i, Measurable fun p : H × V => (m p.1 *ᵥ ballColumn p.2) i := by
    intro i
    simp only [mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ => ((hmeas i j).comp measurable_fst).mul ?_
    exact ((continuous_apply j).comp hcol).measurable.comp measurable_snd
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [harrisBallCoordinates_apply, ballDenom]
  exact (hc _).div (hc _)

theorem ballNormSq_zero : harrisBallNormSq (0 : V) = 0 := by
  simp [harrisBallNormSq]

/-- The orbit integral over `H` of `ψ(m(g)⁻¹ · 0)` is `ballOrbitConstant μ m` times the
integral of `ψ` against the invariant measure of the ball. -/
theorem lintegral_ballOrbit_inv_eq [MeasurableMul₂ H] [MeasurableInv H] (μ : Measure H)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) (hmeas : ∀ i j, Measurable fun g => m g i j)
    (htrans : ∀ z ∈ harrisNegativeBallSet r, ∃ g, harrisBallCoordinates (m g, 0) = z)
    {ψ : V → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, ψ (harrisBallCoordinates (m g⁻¹, 0)) ∂μ =
      ballOrbitConstant μ m * ∫⁻ z, ψ z ∂ballMeasure r := by
  classical
  have hB : ∀ᵐ z ∂ballMeasure r, z ∈ harrisNegativeBallSet r := ae_iff.mpr ballMeasure_compl
  let s : V → H := fun z =>
    if h : z ∈ harrisNegativeBallSet r then Classical.choose (htrans z h) else 1
  have hs : ∀ᵐ z ∂ballMeasure r, harrisBallCoordinates (m (s z), 0) = z := by
    filter_upwards [hB] with z hz
    simp only [s, hz, ↓reduceDIte]
    exact Classical.choose_spec (htrans z hz)
  have hmul : ∀ g h : H, harrisBallCoordinates (m g, harrisBallCoordinates (m h, 0)) =
      harrisBallCoordinates (m (g * h), 0) := by
    intro g h
    have hdom : (m h, (0 : V)) ∈ harrisBallCoordinateDomain r :=
      (mem_harrisBallCoordinateDomain_iff _ _).mpr
        (ballDenom_ne_zero (hm h) (by rw [ballNormSq_zero]; exact one_pos))
    rw [map_mul]
    exact (harrisBallCoordinates_mul hdom).symm
  have hinv : ∀ g : H, ∀ᵐ z ∂ballMeasure r,
      harrisBallCoordinates (m g⁻¹, harrisBallCoordinates (m g, z)) = z := by
    intro g
    filter_upwards [hB] with z hz
    rw [map_inv_eq_matrix_inv]
    exact harrisBallCoordinates_inv_harrisBallCoordinates (hm g) hz
  exact Langlands.lintegral_orbit_inv_eq (μ := μ) (fun g z => harrisBallCoordinates (m g, z))
    (measurable_ballOrbitAction m hmeas)
    (fun g => measurePreserving_harrisBallCoordinates (hm g)) hinv 0 s hs hmul
    isClosed_ballQuarterSet.measurableSet ballMeasure_ballQuarterSet_pos.ne'
    ballMeasure_ballQuarterSet_lt_top.ne hψ

/-- The orbit constant is finite when `μ` is finite on compact sets and the set of `g` moving
the origin into the closed ball `|z|² ≤ 1/4` is compact. -/
theorem ballOrbitConstant_lt_top [TopologicalSpace H] (μ : Measure H)
    [IsFiniteMeasureOnCompacts μ] (m : H →* A)
    (hK : IsCompact {g | harrisBallCoordinates (m g, 0) ∈ ballQuarterSet r}) :
    ballOrbitConstant μ m < ⊤ :=
  ENNReal.div_lt_top hK.measure_lt_top.ne ballMeasure_ballQuarterSet_pos.ne'

end Orbit

/-! ### Entries of matrices moving the origin a bounded distance -/

/-- The Hermitian form of a column with itself, in coordinates. -/
theorem harrisColumnPairing_self (x : N) : harrisColumnPairing x x =
    ((∑ i : Fin r, Complex.normSq (x i.castSucc) - Complex.normSq (x last) : ℝ) : ℂ) := by
  rw [harrisColumnPairing_apply]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]

/-- A matrix preserving the form has a conjugate transpose preserving the form. -/
theorem star_preserves {a : A} (ha : star a * J * a = J) : star (star a) * J * star a = J := by
  rw [star_star]
  have hJ : J * J = 1 := signatureMatrix_sq (r + 1) r
  have h1 : (J * star a * J) * a = 1 := by
    calc (J * star a * J) * a = J * (star a * J * a) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ha, hJ]
  have h2 : a * (J * star a * J) = 1 := mul_eq_one_comm.mp h1
  calc a * J * star a = a * (J * star a * J) * J := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
    _ = J := by rw [h2, Matrix.one_mul]

/-- The column identity `∑ₖ |a_{k,j}|² − |a_{last,j}|² = J_{jj}` for a matrix preserving the
form, in the form of the pairing of the image of a basis vector. -/
theorem sum_normSq_col {a : A} (ha : star a * J * a = J) (j : Fin (r + 1)) :
    ∑ k : Fin r, Complex.normSq (a k.castSucc j) - Complex.normSq (a last j) =
      ∑ k : Fin r, Complex.normSq ((Pi.single j 1 : N) k.castSucc) -
        Complex.normSq ((Pi.single j 1 : N) last) := by
  have h := harrisColumnPairing_mulVec ha (Pi.single j 1) (Pi.single j 1)
  rw [harrisColumnPairing_self, harrisColumnPairing_self] at h
  have hcol : ∀ k, (a *ᵥ (Pi.single j 1 : N)) k = a k j := fun k => by
    simp [mulVec, dotProduct, Pi.single_apply]
  simp only [hcol] at h
  exact_mod_cast h

theorem sum_normSq_col_last {a : A} (ha : star a * J * a = J) :
    ∑ k : Fin r, Complex.normSq (a k.castSucc last) - Complex.normSq (a last last) = -1 := by
  rw [sum_normSq_col ha]
  simp [Fin.castSucc_ne_last]

theorem sum_normSq_row_last {a : A} (ha : star a * J * a = J) :
    ∑ k : Fin r, Complex.normSq (a last k.castSucc) - Complex.normSq (a last last) = -1 := by
  have h := sum_normSq_col_last (star_preserves ha)
  simpa [Matrix.star_apply, Complex.normSq_conj] using h

theorem sum_normSq_row_castSucc {a : A} (ha : star a * J * a = J) (i : Fin r) :
    ∑ k : Fin r, Complex.normSq (a i.castSucc k.castSucc) - Complex.normSq (a i.castSucc last) =
      1 := by
  have h := sum_normSq_col (star_preserves ha) i.castSucc
  simpa [Matrix.star_apply, Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj] using h

/-- Every entry of a form-preserving matrix that moves the origin into the closed ball
`|z|² ≤ 1/4` has absolute value squared at most `4/3`. -/
theorem normSq_le_of_mem_ballQuarterSet {a : A} (ha : star a * J * a = J)
    (hz : harrisBallCoordinates (a, 0) ∈ ballQuarterSet r) (i j : Fin (r + 1)) :
    Complex.normSq (a i j) ≤ 4 / 3 := by
  set S := ∑ k : Fin r, Complex.normSq (a k.castSucc last) with hS
  set δ := Complex.normSq (a last last) with hδ
  have hcol := sum_normSq_col_last ha
  rw [← hS, ← hδ] at hcol
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hδpos : 0 < δ := by linarith
  have hz' : harrisBallNormSq (harrisBallCoordinates (a, 0)) = S / δ := by
    simp only [harrisBallNormSq, harrisBallCoordinates_zero_apply, Complex.normSq_div, ← Finset.sum_div]
    rfl
  have hle : S ≤ δ / 4 := by
    have h1 : S / δ ≤ 1 / 4 := hz'.symm.trans_le hz |>.trans_eq rfl
    rw [div_le_iff₀ hδpos] at h1
    linarith
  have hδle : δ ≤ 4 / 3 := by linarith
  have hSle : S ≤ 1 / 3 := by linarith
  have hlastcol : ∀ k : Fin r, Complex.normSq (a k.castSucc last) ≤ 1 / 3 := fun k =>
    (Finset.single_le_sum (f := fun k : Fin r => Complex.normSq (a k.castSucc last))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k)).trans hSle
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · have hrow := sum_normSq_row_last ha
    rw [← hδ] at hrow
    refine Fin.lastCases (by linarith) (fun j' => ?_) j
    have := Finset.single_le_sum (f := fun k : Fin r => Complex.normSq (a last k.castSucc))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j')
    linarith
  · have hrow := sum_normSq_row_castSucc ha i'
    have hil := hlastcol i'
    refine Fin.lastCases (by linarith) (fun j' => ?_) j
    have := Finset.single_le_sum (f := fun k : Fin r => Complex.normSq (a i'.castSucc k.castSucc))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j')
    linarith

end Langlands.Shimura
