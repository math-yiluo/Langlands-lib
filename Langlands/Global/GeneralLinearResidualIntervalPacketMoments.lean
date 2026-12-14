import Langlands.Global.GeneralLinearResidualIntervalHeckeSpectrum
import Langlands.Representation.Unramified.SatakePacketMoments

/-! # Detecting the separate term of an interval packet formula -/

noncomputable section

set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Langlands.Analysis Langlands.Unramified
open scoped InnerProductSpace

namespace Langlands.Global.GeneralLinearResidual

variable {k r p : ℕ} [Fact p.Prime]

/-- The factor on a diagonal packet pairing for the difference between the
standard Hecke operator and its prescribed eigenvalue at `A`. -/
def intervalPacketFactor (K : PadicField p) (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ)
    (A : Eigenvalues (r + 1)) (s : IntervalCentreSpace m d) : Fin (r + 2) → ℂ :=
  packetEigenvalueFactor (standardHeckeScalar K A)
    (standardHeckeScalar K (intervalEigenvalues m d hsize a q s))

/-- The elementary product majorant is constant under the interval twists. -/
theorem eulerCoefficientBound_intervalEigenvalues (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ)
    (s : IntervalCentreSpace m d) :
    eulerCoefficientBound (intervalEigenvalues m d hsize a q s) =
      ∏ j : Σ i, Fin (m i * d i), (1 + ‖(a j.1 j.2 : ℂ)‖) := by
  simp [eulerCoefficientBound, intervalEigenvalues, Multiset.map_map, Complex.norm_exp]

/-- The Satake parameter of a family with more than one interval avoids
any fixed parameter almost everywhere. -/
theorem ae_intervalEigenvalues_ne (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (hk : 1 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ] (A : Eigenvalues (r + 1)) :
    ∀ᵐ s ∂μ, intervalEigenvalues m d hsize a q s ≠ A := by
  filter_upwards [ae_intervalUnramifiedSpectrum_ne m d hk hm hd a hq μ
    ((A : Multiset ℂˣ).map fun w : ℂˣ => (w : ℂ))] with s hs he
  apply hs
  rw [← intervalEigenvalues_coe_map m d hsize, he]

/-- A finite sum of integrable densities with common multipliers, together
with one separate term, gives the word moments of the original packet. -/
theorem scalarPacketMoments_of_sum
    {ι W Z E : Type*} [Fintype W] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ν : Measure Z} {v : List ι → E} {Y : List ι → W → Z → ℂ}
    {c : List ι → ℂ} {P : Z → ι → ℂ} {Q : ι → ℂ}
    (hY : ∀ l w, Integrable (Y l w) ν)
    (hgram : ∀ l, ⟪v l, v l⟫_ℂ = (∑ w, ∫ z, Y l w z ∂ν) + c l)
    (hstep : ∀ i l w, ∀ᵐ z ∂ν, Y (i :: l) w z = P z i * Y l w z)
    (hc : ∀ i l, c (i :: l) = Q i * c l) :
    HasScalarPacketMoments ν v (fun z => ∑ w, Y [] w z) (c []) P Q := by
  intro l
  have he (w : W) : ∀ᵐ z ∂ν, Y l w z = (l.map (P z)).prod * Y [] w z := by
    induction l with
    | nil => simp
    | cons i l ih =>
      filter_upwards [hstep i l w, ih] with z hz hz'
      rw [hz, hz', List.map_cons, List.prod_cons, mul_assoc]
  have hec : c l = (l.map Q).prod * c [] := by
    clear he
    induction l with
    | nil => simp
    | cons i l ih => rw [hc, ih, List.map_cons, List.prod_cons, mul_assoc]
  have hall : (fun z => ∑ w, Y l w z) =ᵐ[ν] fun z => (l.map (P z)).prod * ∑ w, Y [] w z := by
    filter_upwards [Filter.eventually_all.mpr he] with z hz
    simp only [hz, Finset.mul_sum]
  constructor
  · exact (integrable_finsetSum _ (fun w _ => hY l w)).congr hall
  · rw [← integral_congr_ae hall, integral_finsetSum _ (fun w _ => hY l w), hgram, hec]

/-- Under a diagonal Gram formula for all Hecke words with a common
interval family and a separate term, a joint eigenvector pairing with the
packet detects the separate coefficient and identifies its Satake multiset. -/
theorem satake_eq_of_intervalPacket_sum
    {W Z E : Type*} [Fintype W] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : PadicField p) (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (hk : 1 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ]
    {ν : Measure Z} {u : Z → IntervalCentreSpace m d} (hu : QuasiMeasurePreserving u ν μ)
    {A D : Eigenvalues (r + 1)} {v : List (Fin (r + 2)) → E}
    {Y : List (Fin (r + 2)) → W → Z → ℂ} {c : List (Fin (r + 2)) → ℂ}
    {T S : Fin (r + 2) → Module.End ℂ E}
    (hY : ∀ l w, Integrable (Y l w) ν)
    (hgram : ∀ l, ⟪v l, v l⟫_ℂ = (∑ w, ∫ z, Y l w z ∂ν) + c l)
    (hstep : ∀ i l w, ∀ᵐ z ∂ν, Y (i :: l) w z =
      intervalPacketFactor K m d hsize a q A (u z) i * Y l w z)
    (hc : ∀ i l, c (i :: l) = packetEigenvalueFactor (standardHeckeScalar K A)
      (standardHeckeScalar K D) i * c l)
    (hv : ∀ i l, v (i :: l) = T i (v l) - standardHeckeScalar K A i • v l)
    (hadj : ∀ i x y, ⟪x, S i y⟫_ℂ = ⟪T i x, y⟫_ℂ)
    (hTT : ∀ i j, Commute (T i) (T j)) (hTS : ∀ i j, Commute (T i) (S j))
    {x : E} (hx : ∀ i, T i x = standardHeckeScalar K A i • x) (hne : ⟪x, v []⟫_ℂ ≠ 0) :
    c [] ≠ 0 ∧ D = A := by
  have hmom := scalarPacketMoments_of_sum hY hgram hstep hc
  exact satake_eq_of_packet_moments K (b := fun z => intervalEigenvalues m d hsize a q (u z))
    hmom hv hadj hTT hTS
    (Filter.Eventually.of_forall fun z => (eulerCoefficientBound_intervalEigenvalues m d
      hsize a q (u z)).le) (hu.ae (ae_intervalEigenvalues_ne m d hsize hk hm hd a hq μ A)) hx hne

end Langlands.Global.GeneralLinearResidual
