import Langlands.Representation.RealReductive.UnitaryLieBoostProduct
import Langlands.Representation.RealReductive.UnitaryOrthantProfile
import Langlands.Shimura.Unitary.SignatureBoostRadialMeasure

/-!
# Radial integration of a cone-trace cutoff

The pushforward by the weighted radii in all boost blocks is a scalar
multiple of Lebesgue measure on one positive orthant.
-/

open Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Pos" i:max => Fin (min n (p i))
local notation "Neg" i:max => Fin (n - min n (p i))
local notation "Cross" i:max => Matrix (Pos i) (Neg i) ℂ
local notation "Compact" i:max => unitaryGroup (Pos i) ℂ × unitaryGroup (Neg i) ℂ
local notation "Pairs" i:max => Pos i × Neg i

local instance crossSecondCountable (m k : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℂ))

local instance compactUnitarySecondCountable (m : ℕ) :
    SecondCountableTopology (unitaryGroup (Fin m) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private abbrev halfLineMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem measurePreserving_piCurry_halfLine (I : Type*) [Fintype I]
    (J : I → Type*) [∀ i, Fintype (J i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => ℝ)).symm
      (Measure.pi fun i => Measure.pi fun _ : J i => halfLineMeasure)
      (Measure.pi fun _ : (Σ i, J i) => halfLineMeasure) := by
  let e := (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => ℝ)).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [e.map_apply]
  have hpre : e ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext u
    simp [e, Sigma.forall, Sigma.uncurry]
  rw [hpre, Measure.pi_pi, Fintype.prod_sigma]
  simp only [Measure.pi_pi]

omit [Fintype ι] in
private theorem measurable_signatureBoostWeightedNormSq (i : ι) (w : Pairs i → ℝ) :
    Measurable (signatureBoostWeightedNormSq w) := by
  refine measurable_pi_iff.2 fun j => ?_
  change Measurable (fun B : Cross i => w j * ‖B j.1 j.2‖ ^ 2)
  fun_prop

variable
  [mCompact : ∀ i : ι, MeasurableSpace
    (unitaryGroup (Fin (min n (p i))) ℂ × unitaryGroup (Fin (n - min n (p i))) ℂ)]
  [bCompact : ∀ i : ι, BorelSpace
    (unitaryGroup (Fin (min n (p i))) ℂ × unitaryGroup (Fin (n - min n (p i))) ℂ)]

/-- The product boost measure with flat rectangular factors and prescribed
measures on the compact factors. -/
def unitaryLieBoostHaar (η : ∀ i, Measure (Compact i)) : Measure G :=
  Measure.map (unitaryLieBoostProduct p)
    (Measure.pi fun i => signatureBoostCrossMeasure.prod (η i))

omit bCompact in
private theorem map_unitaryLieBoostWeightedNormSq
    (η : ∀ i, Measure (Compact i)) [∀ i, IsFiniteMeasure (η i)] {θ : Angles}
    (hθ : θ ∈ unitaryLiePositiveAngles p) :
    Measure.map
        (fun (x : ∀ i, Cross i × Compact i) (j : Σ i, Pairs i) =>
          signatureBoostWeightedNormSq (unitaryLieBoostWeights p θ j.1) (x j.1).1 j.2)
        (Measure.pi fun i => signatureBoostCrossMeasure.prod (η i)) =
      (∏ i, (η i univ).toNNReal *
        ∏ j : Pairs i, (Real.pi / unitaryLieBoostWeights p θ i j).toNNReal) •
        (volume : Measure ((Σ i, Pairs i) → ℝ)).restrict (univ.pi fun _ => Ioi 0) := by
  let e := (MeasurableEquiv.piCurry (fun (i : ι) (_ : Pairs i) => ℝ)).symm
  let f (i : ι) : Cross i × Compact i → Pairs i → ℝ :=
    signatureBoostWeightedNormSq (unitaryLieBoostWeights p θ i) ∘ Prod.fst
  let ν (i : ι) : Measure (Cross i × Compact i) := signatureBoostCrossMeasure.prod (η i)
  let ρ (i : ι) : Measure (Pairs i → ℝ) := Measure.pi fun _ => halfLineMeasure
  let c (i : ι) : ℝ≥0 := (η i univ).toNNReal *
    ∏ j : Pairs i, (Real.pi / unitaryLieBoostWeights p θ i j).toNNReal
  have hrad (i : ι) : Measurable (signatureBoostWeightedNormSq (unitaryLieBoostWeights p θ i)) :=
    measurable_signatureBoostWeightedNormSq p i _
  have hf (i : ι) : Measurable (f i) := (hrad i).comp measurable_fst
  have hmap (i : ι) : (ν i).map (f i) = c i • ρ i := by
    change (signatureBoostCrossMeasure.prod (η i)).map
      (signatureBoostWeightedNormSq (unitaryLieBoostWeights p θ i) ∘ Prod.fst) = _
    rw [← Measure.map_map (hrad i) measurable_fst, Measure.map_fst_prod,
      Measure.map_smul _ (hrad i).aemeasurable,
      map_signatureBoostCrossMeasure_weightedNormSq _ (unitaryLieBoostWeights_pos p hθ i),
      ← ENNReal.coe_toNNReal (measure_ne_top (η i) univ)]
    change (η i univ).toNNReal • (_ : Measure (Pairs i → ℝ)) = _
    rw [smul_smul]
    change c i • ((Measure.pi fun _ : Pairs i => (volume : Measure ℝ)).restrict
      (univ.pi fun _ => Ioi 0)) = _
    rw [Measure.restrict_pi_pi]
  let (i : ι) : SigmaFinite ((ν i).map (f i)) :=
    (hmap i).symm ▸ inferInstanceAs (SigmaFinite (c i • ρ i))
  have hprod : Measure.pi (fun i => c i • ρ i) = (∏ i, c i) • Measure.pi ρ := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, Measure.pi_pi]
    simp only [Measure.smul_apply, nnreal_smul_coe_apply, Finset.prod_mul_distrib]
    change (↑(∏ i, c i) : ℝ≥0∞) * _ = _
    rw [ENNReal.ofNNReal_finsetProd]
  change Measure.map (e ∘ fun x i => f i (x i)) (Measure.pi ν) = _
  have hpi : Measurable (fun (x : ∀ i, Cross i × Compact i) i => f i (x i)) :=
    measurable_pi_iff.2 fun i => (hf i).comp (measurable_pi_apply i)
  rw [← Measure.map_map e.measurable hpi,
    Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  simp_rw [hmap]
  rw [hprod, Measure.map_smul _ e.measurable.aemeasurable,
    (measurePreserving_piCurry_halfLine ι (fun i => Pairs i)).map_eq,
    ← Measure.restrict_pi_pi]
  rfl

/-- For a test given by a scalar function of the cone trace on the positive
cone, the orbital integral at sign-aligned angles is a scalar multiple of
the corresponding positive-orthant profile. -/
theorem unitaryLieTorusOrbitGroupIntegral_eq_unitaryOrthantProfile
    (η : ∀ i, Measure (Compact i)) [∀ i, IsFiniteMeasure (η i)] {θ : Angles}
    (hθ : θ ∈ unitaryLiePositiveAngles p) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : ProductMatrices ι n → ℂ}
    (hF : EqOn F (fun X => φ (unitaryLieConeTrace p X)) (unitaryLiePositiveCone p)) :
    unitaryLieTorusOrbitGroupIntegral (unitaryLieBoostHaar p η) F θ =
      (∏ i, (η i univ).toNNReal *
        ∏ j : Pairs i, (Real.pi / unitaryLieBoostWeights p θ i j).toNNReal) •
        unitaryOrthantProfile (Σ i, Pairs i) φ (unitaryLieConeTrace p (torusAngleMap ι n θ)) := by
  let Gφ (g : G) := φ (unitaryLieConeTrace p (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)))
  have hGφ : Continuous Gφ := by
    dsimp only [Gφ]
    have hX : Continuous (fun _ : G => torusAngleMap ι n θ) := continuous_const
    exact hφ.comp ((unitaryLieConeTrace p).continuous.comp
      ((continuous_unitaryLieMatrixConjugation (p := p)).clm_apply hX))
  have hcone (g : G) : unitaryLieMatrixConjugation g (torusAngleMap ι n θ) ∈
      unitaryLiePositiveCone p :=
    unitaryLieMatrixConjugation_mem_positiveCone g (torusAngleMap_mem_positiveCone hθ)
  let rad (x : ∀ i, Cross i × Compact i) (j : Σ i, Pairs i) :=
    signatureBoostWeightedNormSq (unitaryLieBoostWeights p θ j.1) (x j.1).1 j.2
  have hrad : Measurable rad := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (measurable_pi_apply j.2).comp
      ((measurable_signatureBoostWeightedNormSq p j.1 _).comp
        (measurable_fst.comp (measurable_pi_apply j.1)))
  let ψ (u : (Σ i, Pairs i) → ℝ) :=
    φ (unitaryLieConeTrace p (torusAngleMap ι n θ) + ∑ j, u j)
  have hψ : Continuous ψ := by
    dsimp only [ψ]
    fun_prop
  rw [← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap]
  calc
    _ = ∫ g, Gφ g ∂unitaryLieBoostHaar p η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => hF (hcone g)
    _ = ∫ x, Gφ (unitaryLieBoostProduct p x)
        ∂(Measure.pi fun i => signatureBoostCrossMeasure.prod (η i)) := by
      unfold unitaryLieBoostHaar
      let (i : ι) : SecondCountableTopology (Cross i × Compact i) := inferInstance
      let (i : ι) : OpensMeasurableSpace (Cross i × Compact i) := inferInstance
      exact integral_map_of_stronglyMeasurable (unitaryLieBoostProduct p).continuous.measurable
        hGφ.stronglyMeasurable
    _ = ∫ u, ψ u ∂(Measure.map rad (Measure.pi fun i => signatureBoostCrossMeasure.prod (η i))) := by
      rw [integral_map_of_stronglyMeasurable hrad hψ.stronglyMeasurable]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [Gφ, unitaryLieConeTrace_conj_boostProduct, ψ, Fintype.sum_sigma, rad,
          signatureBoostWeightedNormSq]
    _ = _ := by
      have hm : Measure.map rad (Measure.pi fun i => signatureBoostCrossMeasure.prod (η i)) =
          (∏ i, (η i univ).toNNReal *
            ∏ j : Pairs i, (Real.pi / unitaryLieBoostWeights p θ i j).toNNReal) •
            (volume : Measure ((Σ i, Pairs i) → ℝ)).restrict (univ.pi fun _ => Ioi 0) :=
        map_unitaryLieBoostWeightedNormSq p η hθ
      rw [hm, integral_smul_nnreal_measure]
      rfl

end

end Langlands.RealReductive
