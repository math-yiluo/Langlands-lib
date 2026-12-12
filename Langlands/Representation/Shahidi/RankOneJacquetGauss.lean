import Langlands.Representation.Shahidi.RankOneAdditiveMellin
import Langlands.Representation.Shahidi.EqualRankTruncatedConvolution

/-! # The truncated Gauss factor in the rank-one Jacquet integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

/-- The rank-one Gauss factor truncated to the additive lattice of level `d`. -/
def rankOneJacquetGauss (ν : AdditiveHaarMeasure F.Carrier)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (χ : Quasicharacter F.Carrier) (s : ℂ)
    (d : ℤ) : ℂ :=
  ∫ x in ((T).additiveLattice d : Set F.Carrier),
    gaussIntegrand T χ⁻¹ ψ.toAddChar (1 - s) x ∂ν.measure

set_option maxHeartbeats 1300000 in
private theorem integrableOn_rankOneAdditiveMellinKernel
    (ν : AdditiveHaarMeasure F.Carrier) (χ : Quasicharacter F.Carrier)
    (s : ℂ) (d : ℤ) (ϖ : F.Carrierˣ) (hϖ : (T).ord (ϖ : F.Carrier) = 1)
    (hs : ConvergesAt T ϖ χ s) :
    IntegrableOn (rankOneAdditiveMellinKernel F χ s) ((T).additiveLattice d : Set F.Carrier)
      ν.measure := by
  have h := zeta_integrable T ϖ hϖ χ ν (cosetTest T d 0) s hs
  rw [cosetTest_coe, coset_zero] at h
  have he : zetaIntegrand T
      (((T).additiveLattice d : Set F.Carrier).indicator (fun _ => 1)) χ s =
      ((T).additiveLattice d : Set F.Carrier).indicator (rankOneAdditiveMellinKernel F χ s) := by
    funext x
    by_cases hx : x ∈ ((T).additiveLattice d : Set F.Carrier)
    · rw [Set.indicator_of_mem hx]
      simp only [rankOneAdditiveMellinKernel, zetaIntegrand, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp [zetaIntegrand, Set.indicator_of_notMem hx]
  rw [he] at h
  exact (integrable_indicator_iff (additiveLattice_measurableSet T d)).mp h

set_option maxHeartbeats 2500000 in
/-- Integrating the translated scalar Mellin kernel over the Jacquet lattice
factors as the Gauss integral times the Fourier value of the cutoff. -/
theorem rankOneJacquetGauss_mul_cutoff
    (ν : AdditiveHaarMeasure F.Carrier)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (χ : Quasicharacter F.Carrier) (s : ℂ)
    (d : ℤ) (ϖ : F.Carrierˣ) (hϖ : (T).ord (ϖ : F.Carrier) = 1)
    (hs : ConvergesAt T ϖ χ s) (φ : SchwartzBruhat F.Carrier)
    (hφ : ∀ x ∉ ((T).additiveLattice d : Set F.Carrier), φ x = 0) :
    (∫ y in ((T).additiveLattice d : Set F.Carrier),
      ψ.complex (-y) * (∫ x, rankOneAdditiveMellinKernel F χ s x * φ (y + x) ∂ν.measure)
        ∂ν.measure) =
      rankOneJacquetGauss F ν ψ χ s d *
        (∫ y in ((T).additiveLattice d : Set F.Carrier), ψ.complex (-y) * φ y ∂ν.measure) := by
  let L := (T).additiveLattice d
  let κ := rankOneAdditiveMellinKernel F χ s
  let κ' (x : F.Carrier) := κ (-x)
  let w (x : F.Carrier) := ψ.complex (-x)
  have hL : MeasurableSet (L : Set F.Carrier) := additiveLattice_measurableSet T d
  have hmp := Measure.measurePreserving_neg ν.measure
  have hme := (Homeomorph.neg F.Carrier).measurableEmbedding
  have hpre : (fun x : F.Carrier => -x) ⁻¹' (L : Set F.Carrier) = L := by
    ext x
    exact L.neg_mem_iff
  have hκ : IntegrableOn κ (L : Set F.Carrier) ν.measure :=
    integrableOn_rankOneAdditiveMellinKernel F ν χ s d ϖ hϖ hs
  have hκ' : IntegrableOn κ' (L : Set F.Carrier) ν.measure := by
    have h := (hmp.integrableOn_comp_preimage hme).2 hκ
    rw [hpre] at h
    exact h
  have hφI : Integrable φ ν.measure := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hconv (y : F.Carrier) (hy : y ∈ (L : Set F.Carrier)) :
      (∫ x, κ x * φ (y + x) ∂ν.measure) =
        truncatedAdditiveConvolution ν.measure L κ' φ y := by
    rw [← integral_neg_eq_self (fun x => κ x * φ (y + x)) ν.measure,
      truncatedAdditiveConvolution, ← integral_indicator hL]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ (L : Set F.Carrier)
    · rw [Set.indicator_of_mem hx, sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hx, hφ (y + -x) ?_, mul_zero]
      intro h
      apply hx
      change x ∈ L
      simpa only [add_sub_cancel_left, neg_neg] using L.neg_mem (L.sub_mem h hy)
  have hgauss : (∫ x in (L : Set F.Carrier), w x * κ' x ∂ν.measure) =
      rankOneJacquetGauss F ν ψ χ s d := by
    have h := hmp.setIntegral_preimage_emb hme (fun x => ψ.complex x * κ x) (L : Set F.Carrier)
    rw [hpre] at h
    change (∫ x in (L : Set F.Carrier), w x * κ' x ∂ν.measure) =
      ∫ x in (L : Set F.Carrier), ψ.complex x * κ x ∂ν.measure at h
    rw [h, rankOneJacquetGauss]
    apply setIntegral_congr_fun hL
    intro x _
    change ψ.complex x * κ x = _
    rw [mul_comm, rankOneAdditiveMellinKernel_mul_character]
  change (∫ y in (L : Set F.Carrier), w y * (∫ x, κ x * φ (y + x) ∂ν.measure) ∂ν.measure) = _
  calc
    _ = ∫ y in (L : Set F.Carrier), w y * truncatedAdditiveConvolution ν.measure L κ' φ y
        ∂ν.measure := setIntegral_congr_fun hL fun y hy => congrArg (w y * ·) (hconv y hy)
    _ = _ := by
      rw [integral_truncatedAdditiveConvolution ν.measure ψ L hL κ' φ hκ' hφI.integrableOn,
        hgauss]

end Langlands.Shahidi
