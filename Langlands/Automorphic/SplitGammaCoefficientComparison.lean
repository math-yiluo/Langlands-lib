import Langlands.Automorphic.DivisionGammaOrders
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonSmoothTorusBound
import Langlands.Representation.RankinSelberg.RationalContinuationLinearProof

/-! # The matrix gamma order from one coefficient with an arbitrary Haar measure -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma

open MeasureTheory HarmonicAnalysis GodementJacquet RankinSelberg LocalFactor
open SplitGamma
open scoped ENNReal NNReal Matrix

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local notation "T" => F.canonicalTopologicalData
local instance comparisonTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance comparisonValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance comparisonIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance comparisonT2Space : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance comparisonSecondCountableTopology : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance comparisonMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance comparisonBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance comparisonGLTopologicalGroup (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n
local instance comparisonGLMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear (k + 1) F.Carrier) := borel _
local instance comparisonGLBorel (k : ℕ) : BorelSpace (GeneralLinear (k + 1) F.Carrier) := ⟨rfl⟩
local instance comparisonMatrixModuleTopology (n : ℕ) : IsModuleTopology F.Carrier (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (IsModuleTopology F.Carrier (Fin n → Fin n → F.Carrier))
local instance comparisonMatrixBorel (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → F.Carrier))
local instance comparisonMatrixSecondCountable (n : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F.Carrier))

local notation "abv" => normalizedAbsoluteValue T

/-- A compact open coset gives a nonzero zeta value for the specified coefficient. -/
private theorem exists_matrixTest_integral_ne_zero {k : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V)
    (f : biSmoothMatrixCoefficients σ) (g₀ : GeneralLinear (k + 1) F.Carrier)
    (h₀ : f.val g₀ ≠ 0) :
    ∃ Φ : MatrixTestFunction k F.Carrier, ∀ s : ℂ,
      matrixIntegral abv (generalLinearHaar F.Carrier k) Φ s f.val ≠ 0 := by
  let G := GeneralLinear (k + 1) F.Carrier
  let μ := generalLinearHaar F.Carrier k
  obtain ⟨_, H, hH⟩ := biSmoothMatrixCoefficient_continuous_rightFixed σ f
  obtain ⟨K, hKc, hKH⟩ := (T).generalLinearCompactOpen
    (k + 1) (H : Set G) (H.isOpen.mem_nhds H.one_mem)
  let S : Set G := (fun g : G => g₀ * g) '' (K : Set G)
  have hSc : IsCompact S := hKc.image (continuous_const.mul continuous_id)
  have hSo : IsOpen S := (Homeomorph.mulLeft g₀).isOpenMap _ K.isOpen
  have hS₀ : g₀ ∈ S := ⟨1, K.one_mem, mul_one _⟩
  let U := Units.val '' S
  have hUc : IsCompact U := hSc.image Units.continuous_val
  have hUo : IsOpen U := (isOpenEmbedding_generalLinear_val (k + 1)).isOpenMap _ hSo
  have hmem (g : G) : g.val ∈ U ↔ g ∈ S := by
    constructor
    · rintro ⟨g', hg', he⟩
      exact Units.val_injective he ▸ hg'
    · intro hg
      exact ⟨g, hg, rfl⟩
  let Φ : MatrixTestFunction k F.Carrier :=
    Hecke.TestFunction.characteristic ⟨hUc.isClosed, hUo⟩ hUc
  refine ⟨Φ, fun s => ?_⟩
  have hf (g : G) (hg : g ∈ S) : f.val g = f.val g₀ := by
    obtain ⟨u, hu, rfl⟩ := hg
    exact hH u (hKH hu) g₀
  have hdet (g : G) (hg : g ∈ S) : abv g.val.det = abv g₀.val.det := by
    obtain ⟨u, hu, rfl⟩ := hg
    have h := (T).determinantNorm_eq_one_of_mem_compact (k + 1) K.toSubgroup hKc u hu
    have h' : (((T).determinantNorm (k + 1) u : ℝ≥0) : ℝ) = 1 := by rw [h]; rfl
    have h'' : abv u.val.det = 1 := h'
    rw [Units.val_mul, Matrix.det_mul, map_mul, h'', mul_one]
  let z := f.val g₀ * determinantWeight abv g₀ s
  have hpt : matrixIntegrand abv Φ s f.val = S.indicator (fun _ => z) := by
    funext g
    change U.indicator (fun _ => (1 : ℂ)) g.val * f.val g *
      determinantWeight abv g s = _
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem ((hmem g).mpr hg), Set.indicator_of_mem hg,
        one_mul, hf g hg]
      unfold z determinantWeight
      rw [hdet g hg]
    · rw [Set.indicator_of_notMem (fun h => hg ((hmem g).mp h)),
        Set.indicator_of_notMem hg, zero_mul, zero_mul]
  have hmass : (μ.real S : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, measureReal_def, ENNReal.toReal_eq_zero_iff]
    exact not_or.mpr ⟨(hSo.measure_pos μ ⟨g₀, hS₀⟩).ne', hSc.measure_lt_top.ne⟩
  have hdet₀ : g₀.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit).ne_zero
  have hnorm₀ : (abv g₀.val.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((T).normalizedAbs_pos hdet₀).ne'
  change (∫ g, matrixIntegrand abv Φ s f.val g ∂μ) ≠ 0
  rw [hpt, integral_indicator_const z hSo.measurableSet]
  exact mul_ne_zero hmass (mul_ne_zero h₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hnorm₀)))

section Transport

variable {k : ℕ} {B : Type} [Ring B] [Algebra F.Carrier B] [TopologicalSpace B]
  [IsModuleTopology F.Carrier B] [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B]
  (ν : AdditiveHaarMeasure F.Carrier)
  (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)

/-- Cancellation of the determinant density transfers matrix convergence to the split algebra. -/
private theorem integrable_simpleZeta_split (Φ f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) (w : ℂ)
    (h : Integrable (fun g : GeneralLinear (k + 1) F.Carrier =>
      Φ (e.symm g.val) * f (e.symm g.val) * determinantWeight abv g w)
      (generalLinearHaar F.Carrier k)) :
    Integrable (simpleZetaIntegrand (T).normalizedAbs (k + 1) Φ f w)
      (splitMeasure F ν e) := by
  let A := fun X => simpleZetaIntegrand (T).normalizedAbs (k + 1) Φ f w (e.symm X)
  have hpt (g : GeneralLinear (k + 1) F.Carrier) :
      determinantWeight abv g (k + 1 : ℕ) * A g.val =
        Φ (e.symm g.val) * f (e.symm g.val) * determinantWeight abv g w := by
    have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    have ha : ((abv g.val.det : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((T).normalizedAbs_pos hdet).ne'
    unfold A simpleZetaIntegrand
    rw [reducedNormPower_symm F e g.val hdet, mul_comm (determinantWeight _ _ _), mul_assoc]
    unfold determinantWeight
    let z : ℂ := abv g.val.det
    change Φ (e.symm g.val) * f (e.symm g.val) *
      (z ^ (w - (k + 1 : ℕ)) * z ^ ((k + 1 : ℕ) : ℂ)) =
      Φ (e.symm g.val) * f (e.symm g.val) * z ^ w
    rw [← Complex.cpow_add _ _ ha, sub_add_cancel]
  have hA := (GLDeterminantDensity.integrable_generalLinearHaar_natWeight_iff F ν k A).mp
    (h.congr (ae_of_all _ fun g => (hpt g).symm))
  rw [splitMeasure, integrable_map_equiv]
  let S := Set.range (Units.val : GeneralLinear (k + 1) F.Carrier →
    Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)
  have hSm : MeasurableSet S :=
    (isOpenEmbedding_generalLinear_val (k + 1)).isOpen_range.measurableSet
  change Integrable A _
  exact (IntegrableOn.integrable_indicator hA hSm).congr (ae_of_all _ fun X => by
    by_cases hX : X ∈ S
    · exact Set.indicator_of_mem hX _
    · have hnu : ¬ IsUnit (e.symm X) := fun hX' =>
        hX ((isUnit_symm_iff F e X).mp hX')
      rw [Set.indicator_of_notMem hX]
      simp [A, simpleZetaIntegrand, hf _ hnu])

/-- Transposition transfers absolute convergence of the inverse-transpose coefficient
to the dual simple-algebra zeta integral. -/
private theorem integrable_dualZeta_split
    (G : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier → ℂ) (f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) (w : ℂ)
    (h : Integrable (fun g : GeneralLinear (k + 1) F.Carrier =>
      G g.val * f (e.symm g.invᵀ) * determinantWeight abv g w)
      (generalLinearHaar F.Carrier k)) :
    Integrable (simpleZetaIntegrand (T).normalizedAbs (k + 1)
      (fun x => G (e x)ᵀ) (fun x => f (Ring.inverse x)) w) (splitMeasure F ν e) := by
  have : Nontrivial B := e.toEquiv.nontrivial
  let f₀ : B → ℂ := fun x => f (Ring.inverse (e.symm (e x)ᵀ))
  have hf₀ (x : B) (hx : ¬ IsUnit x) : f₀ x = 0 := by
    have hnu : ¬ IsUnit (e.symm (e x)ᵀ) := by
      rw [isUnit_symm_iff, Matrix.isUnit_transpose, isUnit_map_iff]
      exact hx
    change f (Ring.inverse (e.symm (e x)ᵀ)) = 0
    rw [Ring.inverse_non_unit _ hnu]
    exact hf 0 not_isUnit_zero
  have h' : Integrable (fun g : GeneralLinear (k + 1) F.Carrier =>
      G (e (e.symm g.val)) * f₀ (e.symm g.val) * determinantWeight abv g w)
      (generalLinearHaar F.Carrier k) := by
    simpa only [f₀, AlgEquiv.apply_symm_apply, ringInverse_symm_transpose F e] using h
  have hI := integrable_simpleZeta_split F ν e (fun x => G (e x)) f₀ hf₀ w h'
  rw [splitMeasure, integrable_map_equiv] at hI ⊢
  have htr := (measurePreserving_transpose_rectangularMeasure ν (k + 1)
    (k + 1)).integrable_comp_of_integrable hI
  refine htr.congr (ae_of_all _ fun X => ?_)
  change simpleZetaIntegrand (T).normalizedAbs (k + 1)
      (fun x => G (e x)) f₀ w (e.symm Xᵀ) =
    simpleZetaIntegrand (T).normalizedAbs (k + 1)
      (fun x => G (e x)ᵀ) (fun x => f (Ring.inverse x)) w (e.symm X)
  simp only [f₀, simpleZetaIntegrand, AlgEquiv.apply_symm_apply, Matrix.transpose_transpose]
  unfold reducedNormPower
  rw [det_mulLeft_symm, det_mulLeft_symm, Matrix.det_transpose]

/-- The gamma factor of one nonzero split-algebra coefficient has the order of the
matrix gamma expression from any normalized matrix data containing that coefficient. -/
theorem orderAtZero_of_singletonGamma
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V)
    (ψ : UnitaryAdditiveCharacter F.Carrier) {P D : Polynomial ℂ} {c : ℂˣ} {m : ℤ}
    (hdata : GodementJacquet.Padic.NormalizedMatrixFunctionalEquationData F ψ ν σ P D c m)
    (meas : Measure B) [meas.IsAddHaarMeasure] (f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0)
    (hf' : (fun g : GeneralLinear (k + 1) F.Carrier => f (e.symm g.val)) ∈
      biSmoothMatrixCoefficients σ)
    (hnz : ∃ g : GeneralLinear (k + 1) F.Carrier, f (e.symm g.val) ≠ 0)
    (gam : RatFunc ℂ) (hgam₀ : gam ≠ 0)
    (hgam : IsSimpleGammaFactor (T).residueCardinality (T).normalizedAbs
      (k + 1) ψ meas {f} gam) :
    orderAtZero gam = orderAtZero (rationalGammaExpression (residueReflection F) c m P D) := by
  let f' : biSmoothMatrixCoefficients σ := ⟨_, hf'⟩
  obtain ⟨g₀, hg₀⟩ := hnz
  obtain ⟨Φ', htest⟩ := exists_matrixTest_integral_ne_zero F σ f' g₀ hg₀
  let Φ : SchwartzBruhat B := Hecke.TestFunction.pullback (splitHomeomorph F e) Φ'
  have hΦ (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) : Φ (e.symm X) = Φ' X := by
    change Φ' (e (e.symm X)) = Φ' X
    rw [AlgEquiv.apply_symm_apply]
  obtain ⟨ΦHat, hpair, hfe⟩ := hdata.2.2 Φ'
  obtain ⟨R, hR⟩ := hdata.1.2.1 Φ' f'
  obtain ⟨Rd, hRd⟩ := hdata.2.1.2.1 ΦHat f'
  have hR₀ : R ≠ 0 := by
    intro he
    obtain ⟨a, ha⟩ := hR.2
    have h := (ha ((a + 1 : ℝ) : ℂ) (by simp)).2
    rw [he, RatFunc.eval_zero] at h
    exact htest _ h
  obtain ⟨d, hd, hDensity⟩ := GodementJacquet.Padic.exists_integral_regularMatrix_density F k ν
  let μ := splitMeasure F ν e
  have : μ.IsAddHaarMeasure := splitMeasure_isAddHaarMeasure F ν e
  have : SecondCountableTopology B := (splitHomeomorph F e).secondCountableTopology
  have : LocallyCompactSpace B := (splitHomeomorph F e).locallyCompactSpace_iff.mpr inferInstance
  have : T2Space B := (splitHomeomorph F e).symm.t2Space
  let scale := Measure.addHaarScalarFactor meas μ
  have hmeas : meas = scale • μ := Measure.isAddLeftInvariant_eq_smul meas μ
  have hscale : 0 < scale := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure meas μ
  let l : ℂ := scale
  let a : ℂ := l * (d : ℂ)
  have hl₀ : l ≠ 0 := by
    change (scale : ℂ) ≠ 0
    exact_mod_cast hscale.ne'
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha₀ : a ≠ 0 := mul_ne_zero hl₀ hd₀
  have hFourier : simpleFourier ψ (k + 1) meas (Φ : B → ℂ) =
      fun x => l * ΦHat (e x)ᵀ := by
    funext x
    have hbase : simpleFourier ψ (k + 1) (splitMeasure F ν e) (Φ : B → ℂ) x =
        ΦHat (e x)ᵀ := by
      rw [simpleFourier_split, show (fun X => Φ (e.symm X)) = ⇑Φ' from funext hΦ]
      exact ((hpair _).2).symm
    rw [hmeas]
    unfold simpleFourier
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    exact congrArg (l * ·) hbase
  have hDualIntegrand (s : ℂ) :
      simpleZetaIntegrand (T).normalizedAbs (k + 1)
          (simpleFourier ψ (k + 1) meas (Φ : B → ℂ)) (fun x => f (Ring.inverse x)) s =
        fun x => l * simpleZetaIntegrand (T).normalizedAbs (k + 1)
          (fun y => ΦHat (e y)ᵀ) (fun y => f (Ring.inverse y)) s x := by
    rw [hFourier]
    funext x
    simp only [simpleZetaIntegrand, mul_assoc]
  have hPrimal : HasShiftedSimpleZetaValue (T).residueCardinality (T).normalizedAbs
      (k + 1) meas (Φ : B → ℂ) f (RatFunc.C a * R) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb⟩ := hR.1
      refine ⟨b, fun s hs => ?_⟩
      rw [hmeas, simpleZetaShift_eq_jpssShift]
      apply Integrable.smul_measure_nnreal
      apply integrable_simpleZeta_split F ν e Φ f hf
      simp only [hΦ]
      exact hb s hs
    · refine RationalContinuationLinear.continuation_of_eq_on_right
        (hasRationalContinuation_const_mul a hR.2)
        ⟨0, fun s _ => ?_⟩
      rw [simpleZetaShift_eq_jpssShift]
      have hbase := simpleZetaIntegral_split F ν e hDensity Φ f hf (s + jpssShift k)
      unfold simpleZetaIntegral at hbase ⊢
      rw [hmeas, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      change l * (∫ x, simpleZetaIntegrand (T).normalizedAbs (k + 1) Φ f
        (s + jpssShift k) x ∂splitMeasure F ν e) = _
      rw [hbase]
      simp only [hΦ]
      exact (mul_assoc _ _ _).symm
  have hDual : HasShiftedSimpleZetaValue (T).residueCardinality (T).normalizedAbs
      (k + 1) meas (simpleFourier ψ (k + 1) meas (Φ : B → ℂ))
      (fun x => f (Ring.inverse x)) (RatFunc.C (l * a) * Rd) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb⟩ := hRd.1
      refine ⟨b, fun s hs => ?_⟩
      rw [hDualIntegrand, hmeas, simpleZetaShift_eq_jpssShift]
      apply Integrable.smul_measure_nnreal
      apply Integrable.const_mul
      apply integrable_dualZeta_split F ν e ΦHat f hf
      exact hb s hs
    · refine RationalContinuationLinear.continuation_of_eq_on_right
        (hasRationalContinuation_const_mul (l * a) hRd.2)
        ⟨0, fun s _ => ?_⟩
      rw [simpleZetaShift_eq_jpssShift]
      have hbase := dualZetaIntegral_split F ν e hDensity ΦHat f hf (s + jpssShift k)
      unfold simpleZetaIntegral at hbase ⊢
      rw [hDualIntegrand, hmeas, integral_smul_nnreal_measure, NNReal.smul_def,
        Complex.real_smul, integral_const_mul]
      change l * (l * (∫ x, simpleZetaIntegrand (T).normalizedAbs (k + 1)
        (fun y => ΦHat (e y)ᵀ) (fun y => f (Ring.inverse y)) (s + jpssShift k) x
        ∂splitMeasure F ν e)) = _
      rw [hbase]
      simp only [a, matrixIntegral, matrixIntegrand, coefficientIota, mul_assoc]
      rfl
  let δ := residueReflection F
  have hq := (T).residueCardinality_gt_one
  have hδ : (δ : ℂ) = ((T).residueCardinality : ℂ)⁻¹ := coe_residueReflection F
  have hD : D ≠ 0 := hdata.2.1.2.2.polynomial_ne_zero
  have hmatrix := (hfe f' R Rd hR hRd).rational_gamma_identity hq hδ hD
  have hsimple := (RationalGammaComparison.gammaFunctionalEquation_iff_rational_identity
    hq hδ).mp (hgam Φ f (Set.mem_singleton f) _ _ hPrimal hDual)
  simp only [Units.val_one, one_pow, map_one, one_mul] at hmatrix hsimple
  rw [map_mul, show RationalReflection.subst δ (RatFunc.C (l * a)) =
    RatFunc.C (l * a) from (RationalReflection.subst δ).commutes _, hmatrix, map_mul] at hsimple
  let G := rationalGammaExpression δ c m P D
  have hCa₀ : RatFunc.C a ≠ 0 := (map_ne_zero RatFunc.C).mpr ha₀
  have hCl₀ : RatFunc.C l ≠ 0 := (map_ne_zero RatFunc.C).mpr hl₀
  have heq : gam = RatFunc.C l * G := by
    apply mul_right_cancel₀ (mul_ne_zero hCa₀ hR₀)
    linear_combination -hsimple
  have hG₀ : G ≠ 0 := by
    intro h
    exact hgam₀ (by simp [heq, h])
  rw [heq, orderAtZero_mul hCl₀ hG₀, orderAtZero_C, zero_add]

end Transport

end Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma
