import Langlands.Covering.KazhdanPatterson.KPTracePairOrbit
import Langlands.BaseChange.ArchimedeanLeviRadicalScaling
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular

/-! # Relative Weyl factors for real two-block averaging -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖
local notation "D[" d "]" => relativeParabolicDiscriminant B ℝ d
local notation "δ[" d "]" => archimedeanLeviHalfModulus B d

theorem realPairBlock_weyl (hd : IsRegularSemisimple (realPairBlock y v)) :
    W[realPairBlock y v] = W[v] * W[y] * Real.sqrt ‖D[realPairLevi k (y,v)]‖ := by
  obtain ⟨hy,hv⟩ := realPairBlock_regular hd
  let d := realPairLevi k (y,v)
  have hr : ∀ i, IsRegularSemisimple (d i) := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hy
    · exact hv
  have he : (∏ i, weylDiscriminant (d i)) = weylDiscriminant y * weylDiscriminant v :=
    Fin.prod_univ_two (fun i : Fin 2 => weylDiscriminant (d i))
  change Real.sqrt ‖weylDiscriminant ((B).leviEmbedding ℝ d)‖ = _
  rw [weylDiscriminant_leviEmbedding B d hr, he, norm_mul, norm_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (norm_nonneg _), mul_comm W[v] W[y]]

private theorem halfModulus_conj {m : ℕ} (C : BlockShape m) (d a : C.Levi ℝ) :
    archimedeanLeviHalfModulus C (a⁻¹ * d * a) = archimedeanLeviHalfModulus C d := by
  rw [archimedeanLeviHalfModulus_mul, archimedeanLeviHalfModulus_mul,
    mul_comm _ (archimedeanLeviHalfModulus C d), mul_assoc,
    ← archimedeanLeviHalfModulus_mul, ← archimedeanLeviHalfModulus_mul, inv_mul_cancel, mul_one]

/-- The normalized integral after displacement in the unipotent radical. The
power `m` affects the weights, while `T` receives the original orbit points. -/
def realPairTransform (μ : RealOrbitMeasure y) (η : Measure U) (m : ℕ)
    (T : Y → V → U → ℂ) (w : V) : ℂ :=
  (W[y ^ m] * δ[realPairLevi k (y ^ m,w ^ m)]) •
    (∫ q, ∫ n, T (P[y] q) w n ∂η ∂μ.μ)

/-- The integrand on a unipotent orbit factors through displacement for
the `m`-th power of the block diagonal element. -/
def RealPairDisplacement (k : ℕ) [NeZero k] (m : ℕ)
    (F : GeneralLinear (k+2) ℝ → ℂ)
    (T : GeneralLinear k ℝ → GeneralLinear 2 ℝ → (realPairShape k).unipotentRadical ℝ → ℂ) : Prop :=
  (∀ t w, Continuous (T t w)) ∧
  ∀ t w n, F (n.val.val⁻¹ * realPairBlock t w * n.val.val) = T t w
    (parabolicRadicalDisplacement (realPairShape k) (realPairLevi k (t ^ m,w ^ m)) n)

variable {m : ℕ} {F : GeneralLinear (k+2) ℝ → ℂ}
  {T : GeneralLinear k ℝ → GeneralLinear 2 ℝ → (realPairShape k).unipotentRadical ℝ → ℂ}

private theorem RealPairDisplacement.integral (h : RealPairDisplacement k m F T)
    (hd : IsRegularSemisimple ((realPairBlock y v) ^ m)) (η : Measure U) [η.IsHaarMeasure]
    (a : Y) (b : V) :
    W[(realPairBlock y v) ^ m] • (∫ n : U,
      F (n.val.val⁻¹ * realPairBlock (a⁻¹ * y * a) (b⁻¹ * v * b) * n.val.val) ∂η) =
    W[v ^ m] • ((W[y ^ m] * δ[realPairLevi k (y ^ m,(b⁻¹ * v * b) ^ m)]) •
      (∫ n, T (a⁻¹ * y * a) (b⁻¹ * v * b) n ∂η)) := by
  let d := realPairLevi k (y ^ m,v ^ m)
  let e := realPairLevi k ((a⁻¹ * y * a) ^ m,(b⁻¹ * v * b) ^ m)
  have hconj {H : Type} [Group H] (g x : H) :
      (g⁻¹ * x * g) ^ m = g⁻¹ * x ^ m * g := by
    simpa using (map_pow (MulAut.conj g⁻¹) x m).symm
  have he : e = (realPairLevi k (a,b))⁻¹ * d * realPairLevi k (a,b) := by
    unfold e d
    rw [hconj, hconj, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have hD : D[e] = D[d] := by
    rw [he]
    simpa only [inv_inv] using relativeParabolicDiscriminant_conj B ℝ (realPairLevi k (a,b))⁻¹ d
  have hδ : δ[e] = δ[realPairLevi k (y ^ m,(b⁻¹ * v * b) ^ m)] := by
    let g := realPairLevi k (a,1)
    let l := realPairLevi k (y ^ m,(b⁻¹ * v * b) ^ m)
    have he' : e = g⁻¹ * l * g := by
      unfold e g l
      rw [hconj a, ← map_inv, ← map_mul, ← map_mul]
      simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul, mul_one]
    rw [he', halfModulus_conj]
  rw [realPairBlock_pow] at hd ⊢
  have hne : D[e] ≠ 0 := by
    rw [hD]
    exact relativeParabolicDiscriminant_ne_zero B hd
  have hi := integral_realParabolicDisplacement B e hne η (h.1 (a⁻¹ * y * a) (b⁻¹ * v * b))
  rw [hD,hδ] at hi
  simp_rw [h.2]
  rw [realPairBlock_weyl hd, mul_smul, hi, mul_smul, mul_smul]

theorem RealPairDisplacement.orbital (h : RealPairDisplacement k m F T)
    (hd : IsRegularSemisimple ((realPairBlock y v) ^ m))
    (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) (η : Measure U) [η.IsHaarMeasure] :
    W[(realPairBlock y v) ^ m] • orbitalIntegral v ν.μ (realPairAverage μ η F) =
      W[v ^ m] • orbitalIntegral v ν.μ (realPairTransform μ η m T) := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with r
  induction r using Quotient.inductionOn with
  | h b =>
    change _ • realPairAverage μ η F (b⁻¹ * v * b) =
      _ • realPairTransform μ η m T (b⁻¹ * v * b)
    unfold realPairAverage realPairTransform
    rw [← integral_smul, ← integral_smul, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h a => exact h.integral hd η a b

end Langlands.KazhdanPatterson
