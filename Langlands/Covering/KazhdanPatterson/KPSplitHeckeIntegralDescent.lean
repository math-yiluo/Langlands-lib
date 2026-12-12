import Langlands.BaseChange.LeviQuotientIwasawa
import Langlands.Covering.KazhdanPatterson.KPCoveredRadicalDescent
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement

/-! # Reduction of the split Hecke integral identity to constant terms -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
open TwistedVanDijk
open GeneralLinear.BlockShape (singletonLevi singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open Aubert.General.RepresentedParabolic (subgroupCongrContinuous)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped NNReal

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology unipotentSubgroup_locallyCompact
  unipotentSubgroup_secondCountable integralGL_secondCountable glMeasurableSpace glBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => integralGL F r
local notation "B" => singletons r
local notation "U" => GeneralLinear.BlockShape.unipotentSubgroup B F
local notation "μᵤ" => orbitalDescentRadicalHaar (E := F) B

/-- The normalized radical integral of a spherical function at a diagonal element. -/
def kpSplitConstantTerm (f : G → ℂ) (a : Fin r → Fˣ) : ℂ :=
  (kpDiagonalHalfModulus F a : ℂ) *
    ∫ u : U, f (diagonalUnits a * u.val) ∂μᵤ

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))

/-- The normalized radical integral on the cover at a lift of the diagonal power. -/
def kpCoveredSplitConstantTerm (f : σ.Extension → ℂ) (a : Fin r → Fˣ) (δ : σ.Extension) : ℂ :=
  (kpDiagonalHalfModulus F (a ^ n) : ℂ) *
    ∫ u, f (δ * kpBlockRadicalLift σ hn B u) ∂μᵤ

set_option maxHeartbeats 800000 in
private theorem ordinary_split_descent
    (a : Fin r → Fˣ) (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a))
    (f : G → ℂ) (hf : Continuous f)
    (hK : ∀ k : K, ∀ x, f (k.val⁻¹ * x * k.val) = f x) :
    (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ) *
        orbitalIntegral (diagonalUnits a)
          (radicalCompactQuotientMeasure B (glCentralizer (diagonalUnits a))) f =
      kpSplitConstantTerm f a := by
  let d := singletonLevi F a
  let g := diagonalUnits a
  have hg : (B).leviEmbedding F d = g := leviEmbedding_singletonLevi_eq_diagonalUnits a
  have hd : relativeParabolicDiscriminant B F d ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero B (hg.symm ▸ ha)
  let C := glCentralizer g
  let R := twistedRadicalFibre (1 : F ≃ₐ[F] F) B d
  let fU (u : U) := f (g * u.val)
  let fC := twistedOrbitFunction (MonoidHom.id G) g f
  let q (p : U × K) := leftQuotientMap C (p.1.val * p.2.val)
  have hq : Continuous q := (leftQuotient_isOpenQuotientMap C).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hfC : Continuous fC := by
    rw [(leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff]
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hfU : Continuous fU := hf.comp (continuous_const.mul continuous_subtype_val)
  have hslice (p : U × K) : fC (q p) = fU (R p.1) := by
    change f ((p.1.val * p.2.val)⁻¹ * g * (p.1.val * p.2.val)) =
      f (g * (twistedRadicalFibre _ B d p.1).val)
    rw [show (p.1.val * p.2.val)⁻¹ * g * (p.1.val * p.2.val) =
      p.2.val⁻¹ * (p.1.val⁻¹ * g * p.1.val) * p.2.val by group]
    rw [hK, coe_twistedRadicalFibre_one, hg]
    congr 1
    group
  have hOI : orbitalIntegral g (radicalCompactQuotientMeasure B C) f =
      ∫ u, fU u ∂((μᵤ).map R) := by
    change (∫ x, fC x ∂(((μᵤ).prod (standardCompactHaar F r)).map q)) = _
    rw [integral_map hq.measurable.aemeasurable hfC.stronglyMeasurable.aestronglyMeasurable]
    calc
      (∫ p, fC (q p) ∂((μᵤ).prod (standardCompactHaar F r))) =
          ∫ p, fU (R p.1) ∂((μᵤ).prod (standardCompactHaar F r)) :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
      _ = ∫ u, fU (R u) ∂μᵤ := by
        rw [integral_fun_fst (fun u => fU (R u)), probReal_univ, one_smul]
      _ = ∫ u, fU u ∂((μᵤ).map R) :=
        (integral_map (continuous_twistedRadicalFibre (1 : F ≃ₐ[F] F) B d).measurable.aemeasurable
          hfU.stronglyMeasurable.aestronglyMeasurable).symm
  let A := NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F d))
  let M := NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B d : ℝ≥0)
  have hA : A ≠ 0 :=
    fun h => (map_ne_zero (residueAbsoluteNNReal F)).2 hd (NNReal.sqrt_eq_zero.mp h)
  have hpush : (μᵤ).map R = (A⁻¹ * M) • μᵤ := radicalConjugationPushforward F r B μᵤ d hd
  rw [kpWeylDiscriminantFactor_diagonal, hOI, hpush, ← coe_nnreal_smul,
    integral_smul_measure, Complex.real_smul, kpSplitConstantTerm,
    kpDiagonalHalfModulus_eq_sqrt_leviModulus]
  change ((A : ℝ) : ℂ) * (((A⁻¹ * M : ℝ≥0) : ℝ) * (∫ u, fU u ∂μᵤ)) =
    ((M : ℝ) : ℂ) * (∫ u, fU u ∂μᵤ)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← NNReal.coe_mul, mul_inv_cancel_left₀ hA]

set_option maxHeartbeats 800000 in
private theorem covered_split_descent (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (a : Fin r → Fˣ) (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n))
    (δ : σ.Extension) (hδ : projection σ δ = diagonalUnits a ^ n)
    (hC : ∀ c ∈ glCentralizer (diagonalUnits a), Commute (sectionMap σ c) δ)
    (f : σ.Extension → ℂ) (hf : @Continuous _ _ D.topology _ f)
    (hK : ∀ k : D.base, ∀ x, f ((D.lift k)⁻¹ * x * D.lift k) = f x) :
    (kpWeylDiscriminantFactor (diagonalUnits a ^ n) : ℂ) *
        coverOrbitalIntegral σ (diagonalUnits a) δ
          (radicalCompactQuotientMeasure B (glCentralizer (diagonalUnits a))) f =
      kpCoveredSplitConstantTerm σ hn f a δ := by
  let d := singletonLevi F (a ^ n)
  have hg : (B).leviEmbedding F d = diagonalUnits a ^ n := by
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits, map_pow]
  have hd : relativeParabolicDiscriminant B F d ≠ 0 :=
    relativeParabolicDiscriminant_ne_zero B (hg.symm ▸ ha)
  let e : K ≃ₜ* D.base.toSubgroup := subgroupCongrContinuous hD.1.symm
  let μK₀ := standardCompactHaar F r
  let μK : Measure D.base := μK₀.map e
  have hm : Measurable e := e.continuous.measurable
  let _ : IsProbabilityMeasure μK := inferInstanceAs (IsProbabilityMeasure (μK₀.map e))
  have hprod : (μᵤ).prod μK =
      ((μᵤ).prod μK₀).map (Prod.map id e) := by
    rw [← Measure.map_prod_map μᵤ μK₀ measurable_id hm, Measure.map_id]
  have hν :
      kpRadicalCompactQuotientMeasure σ B D μᵤ μK (diagonalUnits a) =
        radicalCompactQuotientMeasure B (glCentralizer (diagonalUnits a)) := by
    rw [kpRadicalCompactQuotientMeasure, hprod, Measure.map_map]
    · rfl
    · exact ((leftQuotient_isOpenQuotientMap (glCentralizer (diagonalUnits a))).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))).measurable
    · exact measurable_id.prodMap hm
  have h := coverOrbitalIntegral_eq_radicalConstantTerm σ hn B D μᵤ μK (diagonalUnits a)
    d δ (hδ.trans hg.symm) hC hd f hf hK
  rw [hν] at h
  rw [← map_pow diagonalUnits, kpWeylDiscriminantFactor_diagonal, kpCoveredSplitConstantTerm,
    kpDiagonalHalfModulus_eq_sqrt_leviModulus]
  exact h

set_option maxHeartbeats 800000 in
/-- On the split regular locus the Hecke integral identity is equivalent to equality
of the two normalized radical integrals. The equivalence applies to the compatible
quotient measure and to its regular right-invariant rescalings. -/
theorem kpHeckeIntegralIdentity_diagonal_iff_constantTerms
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (a : Fin r → Fˣ) (ha : JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n))
    (δ : σ.Extension) (hδ : projection σ δ = diagonalUnits a ^ n)
    (hC : ∀ c ∈ glCentralizer (diagonalUnits a), Commute (sectionMap σ c) δ)
    (f : G → ℂ) (hf : Continuous f)
    (hK : ∀ k : K, ∀ x, f (k.val⁻¹ * x * k.val) = f x)
    (ft : σ.Extension → ℂ) (hft : @Continuous _ _ D.topology _ ft)
    (hKt : ∀ k : D.base, ∀ x, ft ((D.lift k)⁻¹ * x * D.lift k) = ft x) :
    KPHeckeIntegralIdentity σ f ft (diagonalUnits a) δ ↔
      kpCoveredSplitConstantTerm σ hn ft a δ = kpSplitConstantTerm f a := by
  have hpow : Function.Injective (a ^ n) :=
    (kp_isRegularSemisimple_diagonalUnits_iff (a ^ n)).1 (by simpa only [map_pow] using ha)
  have hainj : Function.Injective a := fun i j hij =>
    hpow (show a i ^ n = a j ^ n by rw [hij])
  have hareg := (kp_isRegularSemisimple_diagonalUnits_iff a).2 hainj
  let g := diagonalUnits a
  let C := glCentralizer g
  let ν₀ := radicalCompactQuotientMeasure B C
  let e := kpSplitLeviCentralizerEquiv a hainj
  have he (m : (B).Levi F) : (e m).val = (B).leviEmbedding F m :=
    kpSplitLeviCentralizerEquiv_val a hainj m
  have hclosed : IsClosed (C : Set G) :=
    isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
  have hbase := ordinary_split_descent a hareg f hf hK
  have hcover := covered_split_descent σ hn D hD a ha δ hδ hC ft hft hKt
  constructor
  · intro h
    let _ : (orbitalDescentLeviHaar F B).IsMulRightInvariant :=
      orbitalDescentLeviHaar_isMulRightInvariant F B
    let _ : ((orbitalDescentLeviHaar F B).map e).IsMulRightInvariant :=
      isMulRightInvariant_map e _
    have hν := radicalCompactQuotientMeasure_isCompatible B C e he hclosed
    exact hcover.symm.trans ((h ν₀ hν.regular hν.right_invariant).trans hbase)
  · intro h ν hν hright
    let _ : ν.Regular := hν
    obtain ⟨c, rfl⟩ := exists_nnreal_smul_eq_radicalCompactQuotientMeasure
      B C e he hclosed ν hright
    unfold orbitalIntegral twistedOrbitalIntegral coverOrbitalIntegral
    rw [← coe_nnreal_smul, integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal, Complex.real_smul, mul_left_comm _ ((c : ℝ) : ℂ)]
    exact congrArg ((c : ℂ) * ·) (hcover.trans (h.trans hbase.symm))

end Langlands.KazhdanPatterson
