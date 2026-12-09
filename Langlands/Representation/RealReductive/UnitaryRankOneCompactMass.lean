import Langlands.Representation.RealReductive.UnitarySingleRankOneNormalization
import Langlands.Representation.RealReductive.UnitaryCompactCentralizer

/-!
# Trace-normalized compact rank-one mass
-/

open Filter Function Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.TraceFormula
  MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Operator NNReal Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem HasTraceDensity.nnreal_smul {H : Type*} [MeasurableSpace H] {μ : Measure H}
    {mat : H → ProductMatrices ι n} {V : Submodule ℝ (ProductMatrices ι n)}
    {c : ℝ} (hμ : HasTraceDensity ι n μ mat V c) (a : ℝ≥0) :
    HasTraceDensity ι n (a • μ) mat V ((a : ℝ) * c) := by
  intro b
  simpa only [measureReal_nnreal_smul_apply, ← measureReal_def, mul_div_assoc, mul_assoc]
    using (tendsto_const_nhds (x := (a : ℝ))).mul (hμ b)

/-- The total Haar mass at trace scale one of a compact size-two unitary factor. -/
def unitaryRankOneCompactMass : ℝ := (2 * Real.pi) ^ 3

variable [Unique ι] [DecidableEq ι]

local notation "sig" => definiteSignature ι 2
local notation "K" => productUnitaryGroup ι 2 sig
local notation "U" => signatureUnitary 2 2
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

private theorem toReal_univ_rankOne_definite_scale_one (μ : Measure K) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) 1) :
    μ.real univ = unitaryRankOneCompactMass := by
  let e := unitarySingleFactorEquiv (n := 2) sig
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : CompactSpace K := compactSpace_definiteUnitaryGroup
  let : CompactSpace U := e.toHomeomorph.compactSpace
  let α : TorusAngles ι 2 := fun r => if r.2 = 0 then 0 else Real.pi
  let z := torusPoint ι 2 sig α
  have hcircle (i : ι) (k : Fin 2) :
      circlePoint (α (i, k)) = if k = 0 then 1 else -1 := by
    fin_cases k <;> norm_num [α, circlePoint, Complex.exp_pi_mul_I]
  have hα : vandermonde ι 2 α ≠ 0 := by
    rw [unitaryVandermonde_ne_zero_iff]
    intro i a b hab
    change circlePoint (α (i, a)) = circlePoint (α (i, b)) at hab
    rw [hcircle, hcircle] at hab
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
  have hz : unitaryMatrices ι 2 sig z default = rankOneSignatureMatrix 2 (1, 0) := by
    change Matrix.diagonal (fun k : Fin 2 => circlePoint (α (default, k))) =
      rankOneSignatureMatrix 2 (1, 0)
    simp_rw [hcircle]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [rankOneSignatureMatrix, rankOneJHermitian]
  let v : ℝ × ℂ := (0, ((1 : ℝ) : ℂ))
  have hv : v ∈ rankOneOrbit 2 ((1 : ℝ), 0) := by
    rw [rankOneOrbit_definite]
    simp [v, rankOneQuadraticForm]
  obtain ⟨k, hk⟩ := (mem_rankOneOrbit_iff 2 (1, 0) v).mp hv
  let a : K := e.symm k⁻¹
  have ha : e a = k⁻¹ := e.apply_symm_apply _
  let δ := twistedConj (MonoidHom.id K) a z
  have hδ : unitaryMatrices ι 2 sig δ default = rankOneSignatureMatrix 2 v := by
    rw [← hk, rankOneSignatureMatrix_adjointEquiv]
    change (e a⁻¹).val.val * (unitaryMatrices ι 2 sig z default) * (e a).val.val =
      k.val.val * _ * (k.val⁻¹).val
    rw [map_inv, ha, inv_inv, hz]
    rfl
  obtain ⟨M⟩ := nonempty_orbitMeasures_of_isRegularPoint μ zero_lt_one
    ((isRegularPoint_torusPoint_iff sig α).mpr hα)
  let N := M.conj a
  have hmass : N.centralizer.real univ = (2 * Real.pi) ^ 2 := by
    let E := twistedCentralizerConj (MonoidHom.id K) a z
    have hE : Measurable (E : pointCentralizer ι 2 sig z → pointCentralizer ι 2 sig δ) :=
      E.continuous.measurable
    change ((M.centralizer.map E) univ).toReal = _
    rw [Measure.map_apply hE MeasurableSet.univ, preimage_univ]
    simpa using M.toReal_centralizer_univ_torusPoint ι 2 sig hα
  have hs : rankOneQuadraticForm 1 v ≠ 0 := by
    norm_num [v, rankOneQuadraticForm]
  have hclosed : IsClosed (rankOneOrbit 2 v) := by
    change IsClosed (rankOneOrbit 2 (0, ((1 : ℝ) : ℂ)))
    rw [rankOneOrbit_definiteRepresentative]
    exact isClosed_eq (continuous_rankOneQuadraticForm _) continuous_const
  let f : ℝ × ℂ → ℂ := fun _ => 1
  have h := integral_rankOneAdjointEquiv_eq_normalized_of_singleFactor μ hμ N
    (x := 0) (ρ := 1) zero_lt_one hs (fun X => by rw [hδ]) hclosed
    (f := f) continuous_const (HasCompactSupport.of_compactSpace _)
  change (∫ _ : U, (1 : ℂ) ∂μ.map e) = N.centralizer.real univ •
    rankOneNormalizedOrbitIntegral 2 (0, ((1 : ℝ) : ℂ)) f at h
  have he : Measurable (e : K → U) := e.toHomeomorph.continuous.measurable
  rw [integral_const, measureReal_def, Measure.map_apply he MeasurableSet.univ,
    preimage_univ, hmass, rankOneNormalizedOrbitIntegral_definite_one zero_lt_one] at h
  rw [Complex.real_smul, mul_one, Complex.real_smul, ← Complex.ofReal_mul] at h
  have h' := Complex.ofReal_injective h
  rw [measureReal_def, h', unitaryRankOneCompactMass]
  ring

/-- The full compact Haar measure has mass \(c(2\pi)^3\) at trace scale \(c>0\). -/
theorem toReal_univ_rankOne_definite (μ : Measure K) [IsHaarMeasure μ] {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) c) :
    μ.real univ = c * unitaryRankOneCompactMass := by
  let a : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have ha : a ≠ 0 := fun h => inv_ne_zero hc.ne' (congrArg NNReal.toReal h)
  let : IsHaarMeasure (a • μ) := IsHaarMeasure.nnreal_smul μ ha
  have hμ₁ := hμ.nnreal_smul a
  change HasTraceDensity ι 2 (a • μ) (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) (c⁻¹ * c) at hμ₁
  rw [inv_mul_cancel₀ hc.ne'] at hμ₁
  have h := toReal_univ_rankOne_definite_scale_one (a • μ) hμ₁
  rw [measureReal_nnreal_smul_apply] at h
  change c⁻¹ * μ.real univ = _ at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end

end Langlands.RealReductive
