import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaFourier
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaUnitCoordinates
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Mathlib.MeasureTheory.Group.Prod

/-! # Convolution exchange for simple algebra zeta integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set Filter _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg
open scoped NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] {n : ℕ}

@[simp] theorem simpleWeight_zero (g : Bˣ) : simpleWeight T n g 0 = 1 := by
  simp [simpleWeight, spectralPoint]

theorem simpleWeight_neg (g : Bˣ) (s : ℂ) :
    simpleWeight T n g (-s) = (simpleWeight T n g s)⁻¹ := by
  simp only [simpleWeight, spectralPoint, neg_neg, Complex.cpow_neg, inv_zpow, inv_inv]

variable [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]

theorem simpleWeight_inv (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) (s : ℂ) :
    simpleWeight T n g⁻¹ s = simpleWeight T n g (-s) := by
  rw [simpleWeight_neg]
  calc
    _ = 1 / simpleWeight T n g s := by
      apply (eq_div_iff (simpleWeight_ne_zero T g s)).mpr
      rw [← simpleWeight_mul T hn, inv_mul_cancel, simpleWeight_one]
    _ = _ := one_div _

theorem simpleWeight_sub_degree (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) (s : ℂ) :
    simpleWeight T n g (s - n) = simpleWeight T n g s * (simpleHaarDensity T g : ℂ) := by
  rw [sub_eq_add_neg, simpleWeight_add T, ← simpleWeight_inv T hn g n,
    simpleWeight_degree_eq_modulus T hn]
  rfl

variable [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]

omit [Algebra.IsCentral F.Carrier B] in
/-- The multiplicative Haar measure in additive coordinates is preserved by inversion. -/
theorem simpleUnitHaar_isInvInvariant (μ : Measure B) [μ.IsAddHaarMeasure] :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], (simpleUnitHaar T μ).IsInvInvariant := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : T2Space Bˣ := hval.isEmbedding.t2Space
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  have := simpleUnitHaar_isHaarMeasure T μ
  have := simpleUnitHaar_isMulRightInvariant T μ
  exact Langlands.isInvInvariant_of_isMulRightInvariant (simpleUnitHaar T μ)

/-- Weak absolute convergence of the Mellin integrals for a function on the unit group,
tested by all additive Schwartz–Bruhat functions. -/
def UnitMellinConverges (μ : Measure Bˣ) (n : ℕ) (f : Bˣ → ℂ) (s : ℂ) : Prop :=
  ∀ Φ : SchwartzBruhat B, Integrable (fun g : Bˣ => Φ (g : B) * f g * simpleWeight T n g s) μ

/-- The kernel after changing variables to the product on which the coefficient is evaluated.
The modulus at the second variable converts the inner integration back to additive Haar. -/
def simpleZetaCrossKernel (n : ℕ) (f : Bˣ → ℂ) (s : ℂ) (act : Bˣ → B → B)
    (Φ Ψ : B → ℂ) (g : Bˣ × Bˣ) : ℂ :=
  f g.1 * simpleWeight T n g.1 s *
    (simpleNormModulus T g.2 • (Φ (act g.1 g.2.val) * Ψ g.2.val))

omit [Ring B] [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
private theorem exists_supnorm_of_test (Φ : SchwartzBruhat B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuousOn Φ.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : Φ x = 0
  · simpa only [hx, norm_zero] using le_max_right C 0
  · exact (hC x (subset_tsupport _ hx)).trans (le_max_left _ _)

/-- A compact scalar cover and convergence at complementary exponents justify the two-variable
change of variables in the convolution exchange. -/
theorem integrable_simpleZetaCrossKernel (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) [μ.IsAddHaarMeasure] (Φ Ψ : SchwartzBruhat B)
    (f : Bˣ → ℂ) (hf : Continuous f) (s : ℂ)
    (hf₁ : UnitMellinConverges T (simpleUnitHaar T μ) n f s)
    (hf₂ : UnitMellinConverges T (simpleUnitHaar T μ) n (f ∘ Inv.inv) (n - s))
    (C : Set Bˣ) (hC : IsCompact C) (hfs : Function.support f ⊆ scalarSaturation F.Carrier C)
    (act : Bˣ → B ≃ₜ B) (hact : Continuous fun x : Bˣ × B => act x.1 x.2)
    (hmap : ∀ g, μ.map (act g) = simpleHaarDensity T g • μ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      Integrable (simpleZetaCrossKernel T n f s (fun g => act g) Φ Ψ)
        ((simpleUnitHaar T μ).prod (simpleUnitHaar T μ)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  let η := simpleUnitHaar T μ
  have : η.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T μ
  have : η.IsInvInvariant := simpleUnitHaar_isInvInvariant T μ
  let K := simpleZetaCrossKernel T n f s (fun g => act g) Φ Ψ
  let H (g : Bˣ) (y : B) := Φ (act g y) * Ψ y
  have hH (g : Bˣ) : Integrable (H g) μ :=
    (((Φ.continuous.comp (act g).continuous).mul Ψ.continuous).integrable_of_hasCompactSupport
      Ψ.hasCompactSupport.mul_left)
  have hD : Continuous (simpleNormModulus T : Bˣ → ℝ≥0) :=
    T.continuous_normalizedAbsHom.comp (continuous_regularNorm.comp Units.continuous_val)
  have hact' : Continuous (fun x : Bˣ × Bˣ => act x.1 x.2.val) :=
    hact.comp (continuous_fst.prodMk (Units.continuous_val.comp continuous_snd))
  have hW : Continuous (fun g : Bˣ => simpleWeight T n g s) := continuous_simpleWeight T s
  have hPhi : Continuous (fun x : Bˣ × Bˣ => Φ (act x.1 x.2.val)) := Φ.continuous.comp hact'
  have hPsi : Continuous (fun x : Bˣ × Bˣ => Ψ x.2.val) :=
    Ψ.continuous.comp (Units.continuous_val.comp continuous_snd)
  have hDH : Continuous (fun x : Bˣ × Bˣ => simpleNormModulus T x.2 •
      (Φ (act x.1 x.2.val) * Ψ x.2.val)) :=
    (hD.comp continuous_snd).smul (hPhi.mul hPsi)
  have hK : Continuous K := ((hf.mul hW).comp continuous_fst).mul hDH
  have hKi (g : Bˣ) : Integrable (fun y => K (g, y)) η := by
    change Integrable (fun y : Bˣ => f g * simpleWeight T n g s *
      (simpleNormModulus T y • H g y.val)) (simpleUnitHaar T μ)
    exact ((integrable_simpleNormModulus_smul_iff T μ (H g)).mpr (hH g)).const_mul _
  have hKn (g : Bˣ) : (∫ y, ‖K (g, y)‖ ∂η) =
      ‖f g * simpleWeight T n g s‖ * ∫ y, ‖H g y‖ ∂μ := by
    have he (y : Bˣ) : ‖K (g, y)‖ = ‖f g * simpleWeight T n g s‖ *
        (simpleNormModulus T y • ‖H g y.val‖) := by
      change ‖f g * simpleWeight T n g s * (simpleNormModulus T y • H g y.val)‖ = _
      rw [norm_mul, NNReal.smul_def, norm_smul, NNReal.norm_eq, NNReal.smul_def, smul_eq_mul]
    simp_rw [he]
    rw [integral_const_mul]
    congr 1
    exact integral_simpleNormModulus_smul T μ (fun y => ‖H g y‖)
  obtain ⟨A, hA₀, hA⟩ := exists_supnorm_of_test Φ
  obtain ⟨D, hD₀, hD'⟩ := exists_supnorm_of_test Ψ
  have hΦ : Integrable (fun y => ‖Φ y‖) μ :=
    (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).norm
  have hΨ : Integrable (fun y => ‖Ψ y‖) μ :=
    (Ψ.continuous.integrable_of_hasCompactSupport Ψ.hasCompactSupport).norm
  let c₀ := A * ∫ y, ‖Ψ y‖ ∂μ
  let c₁ := D * ∫ y, ‖Φ y‖ ∂μ
  have hc₀ : 0 ≤ c₀ := mul_nonneg hA₀ (integral_nonneg fun _ => norm_nonneg _)
  have hc₁ : 0 ≤ c₁ := mul_nonneg hD₀ (integral_nonneg fun _ => norm_nonneg _)
  have h₀ (g : Bˣ) : (∫ y, ‖H g y‖ ∂μ) ≤ c₀ := by
    dsimp only [c₀]
    rw [← integral_const_mul]
    exact integral_mono (hH g).norm (hΨ.const_mul A) fun y => by
      dsimp only [H]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
  have h₁ (g : Bˣ) : (∫ y, ‖H g y‖ ∂μ) ≤ c₁ * (simpleHaarDensity T g : ℝ) := by
    let e := (act g).toMeasurableEquiv
    have hv (r : B → ℝ) : (∫ y, r (act g y) ∂μ) =
        (simpleHaarDensity T g : ℝ) * ∫ y, r y ∂μ := by
      change (∫ y, r (e y) ∂μ) = _
      rw [← e.measurableEmbedding.integral_map r]
      change (∫ y, r y ∂μ.map (act g)) = _
      rw [hmap g, integral_smul_nnreal_measure]
      rfl
    have hV : Integrable (fun y => ‖Φ (act g y)‖) μ := by
      change Integrable ((fun y : B => ‖Φ y‖) ∘ e) μ
      apply e.measurableEmbedding.integrable_map_iff.mp
      change Integrable (fun y : B => ‖Φ y‖) (μ.map (act g))
      rw [hmap g]
      exact hΦ.smul_measure_nnreal
    calc
      _ ≤ ∫ y, D * ‖Φ (act g y)‖ ∂μ :=
        integral_mono (hH g).norm (hV.const_mul D) fun y => by
          dsimp only [H]
          rw [norm_mul, mul_comm D]
          exact mul_le_mul_of_nonneg_left (hD' y) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul, hv (fun y => ‖Φ y‖)]; dsimp only [c₁]; ring
  obtain ⟨Ξ, hΞ⟩ := exists_test_eq_one_of_boundedModulus T C hC
  obtain ⟨Ξ', hΞ'⟩ := exists_test_eq_one_of_boundedModulus T (Inv.inv '' C) (hC.image continuous_inv)
  let U (g : Bˣ) := Ξ (g : B) * f g * simpleWeight T n g s
  let V (g : Bˣ) := Ξ' ((g⁻¹ : Bˣ) : B) * f g * simpleWeight T n g (s - n)
  have hV : Integrable V η := by
    have he := (measurePreserving_inv η).integrable_comp_of_integrable (hf₂ Ξ')
    simpa only [Function.comp_def, V, inv_inv, simpleWeight_inv T hn, neg_sub] using he
  have hM : Integrable (fun g => c₀ * ‖U g‖ + c₁ * ‖V g‖) η :=
    ((hf₁ Ξ).norm.const_mul c₀).add (hV.norm.const_mul c₁)
  apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hKi, hM.mono' hK.norm.aestronglyMeasurable.integral_prod_right' ?_⟩
  filter_upwards [] with g
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hKn g]
  by_cases hfg : f g = 0
  · simp [hfg, U, V]
  by_cases hg : simpleNormModulus T g ≤ 1
  · have hU : U g = f g * simpleWeight T n g s := by
      simp only [U, hΞ g (hfs hfg) hg, one_mul]
    rw [hU]
    exact ((mul_le_mul_of_nonneg_left (h₀ g) (norm_nonneg _)).trans_eq (mul_comm _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hc₁ (norm_nonneg _)))
  · have hgi : simpleNormModulus T g⁻¹ ≤ 1 := by
      rw [map_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hg))
    have hgi' : g⁻¹ ∈ scalarSaturation F.Carrier (Inv.inv '' C) :=
      mem_scalarSaturation_inv F.Carrier (by simpa only [inv_inv] using hfs hfg)
    have hVg : V g = f g * simpleWeight T n g s * (simpleHaarDensity T g : ℂ) := by
      dsimp only [V]
      rw [hΞ' g⁻¹ hgi' hgi, one_mul, simpleWeight_sub_degree T hn]
      ring
    have hVn : ‖V g‖ = ‖f g * simpleWeight T n g s‖ * (simpleHaarDensity T g : ℝ) := by
      rw [hVg, norm_mul]
      congr 1
      rw [Complex.norm_real, NNReal.norm_eq]
    rw [hVn]
    refine (mul_le_mul_of_nonneg_left (h₁ g) (norm_nonneg _)).trans ?_
    rw [show ‖f g * simpleWeight T n g s‖ * (c₁ * (simpleHaarDensity T g : ℝ)) =
      c₁ * (‖f g * simpleWeight T n g s‖ * (simpleHaarDensity T g : ℝ)) by ring]
    exact le_add_of_nonneg_left (mul_nonneg hc₀ (norm_nonneg _))

/-- The test and its reduced norm weight on the unit group. -/
def unitMellinTest (n : ℕ) (Φ : B → ℂ) (s : ℂ) (g : Bˣ) : ℂ :=
  Φ (g : B) * simpleWeight T n g s

omit [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
theorem integral_simpleZetaCrossKernel (μ : Measure B) [μ.IsAddHaarMeasure]
    (f : Bˣ → ℂ) (s : ℂ) (act : Bˣ → B → B) (Φ Ψ : B → ℂ) (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      (∫ y : Bˣ, simpleZetaCrossKernel T n f s act Φ Ψ (g, y) ∂simpleUnitHaar T μ) =
        f g * simpleWeight T n g s * ∫ y, Φ (act g y) * Ψ y ∂μ := by
  let := T.topology
  intro _
  simp only [simpleZetaCrossKernel, integral_const_mul]
  congr 1
  exact integral_simpleNormModulus_smul T μ (fun y => Φ (act g y) * Ψ y)

/-- The two product kernels of the zeta convolution exchange are integrable and have equal
integrals. Each kernel uses the same coefficient evaluated at the product of the two units. -/
theorem integral_unitMellin_convolution_exchange (hn : Module.finrank F.Carrier B = n ^ 2)
    (ν : AdditiveHaarMeasure B) (Φ Ψ : SchwartzBruhat B) (f : Bˣ → ℂ) (hf : Continuous f) (s : ℂ)
    (hf₁ : UnitMellinConverges T (simpleUnitHaar T ν.measure) n f s)
    (hf₂ : UnitMellinConverges T (simpleUnitHaar T ν.measure) n (f ∘ Inv.inv) (n - s))
    (C : Set Bˣ) (hC : IsCompact C) (hfs : Function.support f ⊆ scalarSaturation F.Carrier C) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (ψ : UnitaryAdditiveCharacter F.Carrier),
      let η := simpleUnitHaar T ν.measure
      let K₁ (x : Bˣ × Bˣ) := unitMellinTest T n Φ s x.1 *
        unitMellinTest T n (simpleFourier ψ n ν.measure Ψ) (n - s) x.2 * f (x.1 * x.2⁻¹)
      let K₂ (x : Bˣ × Bˣ) := unitMellinTest T n (simpleFourier ψ n ν.measure Φ) (n - s) x.1 *
        unitMellinTest T n Ψ s x.2 * f (x.1⁻¹ * x.2)
      Integrable K₁ (η.prod η) ∧ Integrable K₂ (η.prod η) ∧
        (∫ x, K₁ x ∂η.prod η) = ∫ x, K₂ x ∂η.prod η := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _ ψ η K₁ K₂
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : T2Space Bˣ := hval.isEmbedding.t2Space
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  have : η.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T ν.measure
  have : η.IsMulRightInvariant := simpleUnitHaar_isMulRightInvariant T ν.measure
  have : η.IsInvInvariant := simpleUnitHaar_isInvInvariant T ν.measure
  let L := unitLeftHomeomorph (B := B)
  let R := unitRightHomeomorph (B := B)
  let Φ' := simpleFourierSBOfDegree ψ (degree_pos hn) ν Φ
  let Ψ' := simpleFourierSBOfDegree ψ (degree_pos hn) ν Ψ
  let J₁ := simpleZetaCrossKernel T n f s (fun g => L g) Φ Ψ'
  let J₂ := simpleZetaCrossKernel T n (f ∘ Inv.inv) (n - s) (fun g => R g) Φ' Ψ
  have hIL : Integrable J₁ (η.prod η) :=
    integrable_simpleZetaCrossKernel T hn ν.measure Φ Ψ' f hf s hf₁ hf₂ C hC hfs L
      ((Units.continuous_val.comp continuous_fst).mul continuous_snd)
      (fun g => map_mul_left_addHaar_eq_simpleHaarDensity T ν.measure g)
  have hinv : (f ∘ Inv.inv) ∘ Inv.inv = f := by funext g; simp [Function.comp_def]
  have hc : (n : ℂ) - ((n : ℂ) - s) = s := by ring
  have hfs' : Function.support (f ∘ Inv.inv) ⊆ scalarSaturation F.Carrier (Inv.inv '' C) :=
    fun g hg => mem_scalarSaturation_inv F.Carrier (hfs hg)
  have hIR : Integrable J₂ (η.prod η) :=
    integrable_simpleZetaCrossKernel T hn ν.measure Φ' Ψ _ (hf.comp continuous_inv) (n - s)
      hf₂ (by simpa only [hinv, hc] using hf₁) (Inv.inv '' C) (hC.image continuous_inv) hfs' R
      (continuous_snd.mul (Units.continuous_val.comp continuous_fst))
      (fun g => map_mul_right_addHaar_eq_simpleHaarDensity T ν g)
  let swap : (Bˣ × Bˣ) ≃ᵐ (Bˣ × Bˣ) := MeasurableEquiv.prodComm
  let e₁ := (swap.trans (MeasurableEquiv.shearDivRight Bˣ).symm).trans swap
  let e₂ := (swap.trans (MeasurableEquiv.shearMulRight Bˣ)).trans swap
  let eInv := (MeasurableEquiv.inv Bˣ).prodCongr (MeasurableEquiv.refl Bˣ)
  have he₁ : MeasurePreserving e₁ (η.prod η) (η.prod η) := measurePreserving_mul_prod η η
  have he₂ : MeasurePreserving e₂ (η.prod η) (η.prod η) :=
    (measurePreserving_swap (μ := η) (ν := η)).comp (measurePreserving_prod_mul_swap η η)
  have heInv : MeasurePreserving eInv (η.prod η) (η.prod η) :=
    (measurePreserving_inv η).prod (MeasurePreserving.id η)
  have hd (g : Bˣ) (c : ℂ) : simpleNormModulus T g • c =
      (simpleWeight T n g s * simpleWeight T n g (n - s)) * c := by
    rw [← simpleWeight_add T, show s + ((n : ℂ) - s) = n by ring,
      simpleWeight_degree_eq_modulus T hn]
    rfl
  have hL : K₁ ∘ e₁ = J₁ := by
    funext p
    obtain ⟨k, y⟩ := p
    change (Φ ((k * y : Bˣ) : B) * simpleWeight T n (k * y) s) *
      (simpleFourier ψ n ν.measure Ψ (y : B) * simpleWeight T n y (n - s)) * f (k * y * y⁻¹) =
      f k * simpleWeight T n k s * (simpleNormModulus T y • (Φ ((k : B) * (y : B)) * Ψ' y.val))
    rw [mul_inv_cancel_right, hd, simpleWeight_mul T hn, simpleFourierSBOfDegree_apply, Units.val_mul]
    ring
  have hR : K₂ ∘ e₂ = J₂ := by
    funext p
    obtain ⟨k, y⟩ := p
    change (simpleFourier ψ n ν.measure Φ ((y * k : Bˣ) : B) *
      simpleWeight T n (y * k) (n - s)) *
      (Ψ (y : B) * simpleWeight T n y s) * f ((y * k)⁻¹ * y) =
      f k⁻¹ * simpleWeight T n k (n - s) * (simpleNormModulus T y • (Φ' (y.val * k.val) * Ψ y.val))
    rw [mul_inv_rev, mul_assoc k⁻¹, inv_mul_cancel, mul_one, hd, simpleWeight_mul T hn,
      simpleFourierSBOfDegree_apply, Units.val_mul]
    ring
  refine ⟨(he₁.integrable_comp_emb e₁.measurableEmbedding).mp (hL ▸ hIL),
    (he₂.integrable_comp_emb e₂.measurableEmbedding).mp (hR ▸ hIR), ?_⟩
  rw [← he₁.integral_comp e₁.measurableEmbedding K₁,
    ← he₂.integral_comp e₂.measurableEmbedding K₂]
  change (∫ x, (K₁ ∘ e₁) x ∂η.prod η) = ∫ x, (K₂ ∘ e₂) x ∂η.prod η
  rw [hL, hR, ← heInv.integral_comp eInv.measurableEmbedding J₂]
  have hIJ₂ := heInv.integrable_comp_of_integrable hIR
  rw [integral_prod J₁ hIL]
  change _ = ∫ x, (J₂ ∘ eInv) x ∂η.prod η
  rw [integral_prod (J₂ ∘ eInv) hIJ₂]
  simp only [Function.comp_apply]
  apply integral_congr_ae
  filter_upwards [] with k
  have h₂ (y : Bˣ) : J₂ (eInv (k, y)) =
      simpleZetaCrossKernel T n f (s - n) (fun g x => x * (g⁻¹ : Bˣ).val) Φ' Ψ (k, y) := by
    change f (k⁻¹)⁻¹ * simpleWeight T n k⁻¹ (n - s) * _ = _
    simp only [simpleZetaCrossKernel, inv_inv, simpleWeight_inv T hn, neg_sub]
    rfl
  simp_rw [h₂]
  rw [integral_simpleZetaCrossKernel T ν.measure f s (fun g => L g) Φ Ψ' k,
    integral_simpleZetaCrossKernel T ν.measure f (s - n) _ Φ' Ψ k]
  change f k * simpleWeight T n k s * (∫ y, Φ ((k : B) * y) * Ψ' y ∂ν.measure) =
    f k * simpleWeight T n k (s - n) * (∫ x, Φ' (x * (k⁻¹ : Bˣ).val) * Ψ x ∂ν.measure)
  dsimp only [Φ', Ψ']
  simp_rw [simpleFourierSBOfDegree_apply]
  rw [← integral_simpleFourier_cross T ν (degree_pos hn) k Φ Ψ ψ,
    simpleWeight_sub_degree T hn]
  ring

end Langlands.GodementJacquet.SimpleAlgebra
