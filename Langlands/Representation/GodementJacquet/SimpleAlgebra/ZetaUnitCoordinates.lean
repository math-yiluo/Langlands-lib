import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaRationality
import Langlands.Analysis.Local.PolynomialZeroSet

/-! # Additive integration in unit coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.LocalFactor.PadicAbelian
open scoped NNReal

universe u

section Conull

variable {K B : Type*} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B]

include K in
/-- The nonunit locus of a finite-dimensional algebra has additive Haar measure zero. -/
theorem ae_isUnit_addHaar (μ : Measure B) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, IsUnit x := by
  classical
  borelize K
  have := LocalFieldTopology.t2Space K
  have := LocalFieldTopology.secondCountableTopology K
  have := Langlands.LocalField.nhdsNE_zero_neBot K
  have : Infinite K := infinite_univ_iff.mp (infinite_of_mem_nhds (0 : K) Filter.univ_mem)
  have := IsModuleTopology.isTopologicalRing K B
  have : T2Space B := t2Space_of_finiteDimensional K B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional K B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional K B
  let I := Fin (Module.finrank K B)
  let b := Module.finBasis K B
  let e : B ≃L[K] (I → K) :=
    { toLinearEquiv := b.equivFun
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  let R : Matrix I I (MvPolynomial I K) := fun i j =>
    ∑ k : I, MvPolynomial.C (Algebra.leftMulMatrix b (b k) i j) * MvPolynomial.X k
  let P := R.det
  have hP (x : I → K) : MvPolynomial.eval x P = (Algebra.norm K : B →* K) (e.symm x) := by
    dsimp only [P]
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    have he : e.symm x = ∑ k : I, x k • b k := by
      change b.equivFun.symm x = _
      exact b.equivFun_symm_apply x
    rw [he]
    change MvPolynomial.eval x (R i j) = (Algebra.leftMulMatrix b (∑ k : I, x k • b k)) i j
    simp only [R, _root_.map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hP₀ : P ≠ 0 := by
    intro h
    have he := hP (e 1)
    simp only [h, map_zero, e.symm_apply_apply, map_one, zero_ne_one] at he
  let νK : Measure K := Measure.addHaar
  let νI : Measure (I → K) := Measure.pi fun _ => νK
  let νB : Measure B := νI.map e.symm
  have : νI.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : νB.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map νI
  have he : ∀ᵐ x ∂νI, IsUnit (e.symm x) := by
    filter_upwards [Langlands.Analysis.ae_eval_ne_zero νK _ P hP₀] with x hx
    change MvPolynomial.eval x P ≠ 0 at hx
    rw [hP, Algebra.norm_eq_matrix_det b, ← isUnit_iff_ne_zero,
      ← Matrix.isUnit_iff_isUnit_det, Algebra.leftMulMatrix_apply,
      LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff] at hx
    exact hx
  have hB : ∀ᵐ y ∂νB, IsUnit y :=
    (e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff).mpr he
  rw [Measure.isAddLeftInvariant_eq_smul μ νB]
  exact ae_smul_measure hB _

end Conull

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B]

/-- The forward additive Haar modulus of a unit, as a multiplicative homomorphism. -/
def simpleNormModulus : Bˣ →* ℝ≥0 :=
  T.normalizedAbsHom.toMonoidHom.comp ((Algebra.norm F.Carrier).comp (Units.coeHom B))

theorem simpleNormModulus_pos (g : Bˣ) : 0 < simpleNormModulus T g :=
  pos_iff_ne_zero.mpr ((Group.isUnit g).map (simpleNormModulus T)).ne_zero

theorem simpleHaarDensity_eq_inv_modulus (g : Bˣ) :
    simpleHaarDensity T g = (simpleNormModulus T g)⁻¹ :=
  map_inv (simpleNormModulus T) g

variable [FiniteDimensional F.Carrier B]

theorem simpleWeight_degree_eq_modulus [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]
    {n : ℕ} (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) :
    simpleWeight T n g n = (simpleNormModulus T g : ℂ) := by
  rw [simpleWeight_degree T hn]
  rfl

section Density

variable [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the conull unit locus, weighting by the forward modulus cancels the multiplicative
Haar density for the convergence test. -/
theorem integrable_simpleNormModulus_smul_iff (μ : Measure B) [μ.IsAddHaarMeasure] (f : B → E) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      Integrable (fun g : Bˣ => simpleNormModulus T g • f (g : B)) (simpleUnitHaar T μ) ↔
        Integrable f μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  have hval := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F.Carrier) (A := B)).measurableEmbedding
  have hμ : μ.restrict (range (Units.val : Bˣ → B)) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_isUnit_addHaar (K := F.Carrier) μ).mono fun _ h => h
  rw [simpleUnitHaar,
    integrable_withDensity_iff_integrable_smul (continuous_simpleHaarDensity T).measurable]
  simp_rw [smul_smul, simpleHaarDensity_eq_inv_modulus T,
    inv_mul_cancel₀ (simpleNormModulus_pos T _).ne', one_smul]
  change Integrable (f ∘ (Units.val : Bˣ → B)) (μ.comap Units.val) ↔ _
  rw [← hval.integrableOn_range_iff_comap, IntegrableOn, hμ]

/-- On the conull unit locus, the forward modulus converts the integral back to additive Haar. -/
theorem integral_simpleNormModulus_smul (μ : Measure B) [μ.IsAddHaarMeasure] (f : B → E) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      (∫ g : Bˣ, simpleNormModulus T g • f (g : B) ∂simpleUnitHaar T μ) = ∫ x, f x ∂μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  have hval := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F.Carrier) (A := B)).measurableEmbedding
  have hμ : μ.restrict (range (Units.val : Bˣ → B)) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_isUnit_addHaar (K := F.Carrier) μ).mono fun _ h => h
  rw [simpleUnitHaar,
    integral_withDensity_eq_integral_smul (continuous_simpleHaarDensity T).measurable]
  simp_rw [smul_smul, simpleHaarDensity_eq_inv_modulus T,
    inv_mul_cancel₀ (simpleNormModulus_pos T _).ne', one_smul]
  rw [← hval.integral_map, hval.map_comap, hμ]

end Density

section BoundedScalars

variable [IsSimpleRing B] [TopologicalSpace B]

/-- The bounded-modulus part of a compact scalar saturation has compact closure in the
algebra. A compact open additive subgroup therefore contains this part. -/
theorem exists_test_eq_one_of_boundedModulus (C : Set Bˣ) (hC : IsCompact C) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], ∃ Ξ : SchwartzBruhat B,
      ∀ g ∈ scalarSaturation F.Carrier C, simpleNormModulus T g ≤ 1 → Ξ (g : B) = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F.Carrier B
  have hd : Continuous (simpleNormModulus T : Bˣ → ℝ≥0) :=
    T.continuous_normalizedAbsHom.comp (continuous_regularNorm.comp Units.continuous_val)
  obtain ⟨d, hd₀, hmin⟩ := hC.exists_forall_le' hd.continuousOn (a := 0)
    (fun g _ => simpleNormModulus_pos T g)
  have hdR : 0 < (d : ℝ) := hd₀
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((d : ℝ)⁻¹) hq
  let a₀ := uniformizerUnit T ^ (-(N : ℤ))
  have ha₀ : T.normalizedAbs (a₀ : F.Carrier) = (T.residueCardinality : ℝ) ^ N := by
    simpa only [a₀, neg_neg, zpow_natCast] using uniformizerUnit_zpow_abs T (-(N : ℤ))
  have hN₁ : 1 ≤ (T.residueCardinality : ℝ) ^ N := one_le_pow₀ hq.le
  let D := (fun a : F.Carrier => (a₀ : F.Carrier) * a) '' (T.Integers : Set F.Carrier)
  have hD : IsCompact D := T.isCompact_integers.image (continuous_const.mul continuous_id)
  let S := (fun x : F.Carrier × Bˣ => x.1 • (x.2 : B)) '' (D ×ˢ C)
  have hS : IsCompact S := (hD.prod hC).image (continuous_fst.smul
    (Units.continuous_val.comp continuous_snd))
  obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_superset _ hS
  refine ⟨Hecke.TestFunction.characteristic ⟨hLc.isClosed, hLo⟩ hLc, ?_⟩
  rintro g ⟨a, k, hk, rfl⟩ hg
  have hscalar : (simpleNormModulus T (algebraScalarUnit F.Carrier (B := B) a) : ℝ) =
      T.normalizedAbs (a : F.Carrier) ^ Module.finrank F.Carrier B := by
    change (T.normalizedAbsHom (Algebra.norm F.Carrier
      (algebraMap F.Carrier B (a : F.Carrier))) : ℝ) = _
    rw [Algebra.norm_algebraMap, map_pow, NNReal.coe_pow]
    rfl
  have hprod : T.normalizedAbs (a : F.Carrier) ^ Module.finrank F.Carrier B *
      (simpleNormModulus T k : ℝ) ≤ 1 := by
    rw [← hscalar]
    rw [map_mul] at hg
    exact_mod_cast (show simpleNormModulus T (algebraScalarUnit F.Carrier a) *
        simpleNormModulus T k ≤ 1 from hg)
  have hpow : T.normalizedAbs (a : F.Carrier) ^ Module.finrank F.Carrier B ≤ (d : ℝ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hdR).mpr
    exact (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ (simpleNormModulus T k : ℝ) from hmin k hk)
      (pow_nonneg (T.normalizedAbs_nonneg _) _)).trans hprod
  have haB : T.normalizedAbs (a : F.Carrier) ≤ T.normalizedAbs (a₀ : F.Carrier) := by
    rw [ha₀]
    by_cases ha : T.normalizedAbs (a : F.Carrier) ≤ 1
    · exact ha.trans hN₁
    · exact ((le_self_pow₀ (le_of_not_ge ha) Module.finrank_pos.ne').trans hpow).trans hN.le
  have haD : (a : F.Carrier) ∈ D := by
    refine ⟨(a₀⁻¹ : F.Carrierˣ).val * (a : F.Carrier), ?_, by simp⟩
    apply (T.normalizedAbs_le_one_iff_mem_integers _).mp
    have h := T.normalizedAbs_mul ((a₀⁻¹ : F.Carrierˣ).val) (a₀ : F.Carrier)
    rw [Units.inv_mul, T.normalizedAbs_one] at h
    rw [T.normalizedAbs_mul, h]
    exact mul_le_mul_of_nonneg_left haB (T.normalizedAbs_nonneg _)
  have haS : ((algebraScalarUnit F.Carrier a * k : Bˣ) : B) ∈ S := by
    refine ⟨((a : F.Carrier), k), ⟨haD, hk⟩, ?_⟩
    exact (algebraScalarUnit_mul_val F.Carrier a k).symm
  exact Set.indicator_of_mem (hL haS) (1 : B → ℂ)

end BoundedScalars

end Langlands.GodementJacquet.SimpleAlgebra
