import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.KappaLiftInversionMatching
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneBumpTests
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTraceAverage
import Langlands.Shimura.PEL.HarrisRegularEllipticConjugacyAverage
import Langlands.Shimura.PEL.HarrisRegularEllipticOpen
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction

/-! # Comparing an elliptic conjugacy average with a regular character -/

noncomputable section

open Algebra Matrix MeasureTheory MeasureTheory.Measure NumberField Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

private theorem mem_regularElliptic_normalized_inv {γ : G}
    (hγ : IsRegularSemisimple D C γ) (he : IsElliptic D C γ) :
    IsRegularSemisimple D C ((normalized σ γ)⁻¹ : G₁).val ∧
      IsElliptic D C ((normalized σ γ)⁻¹ : G₁).val := by
  let g := (normalized σ γ).val
  have hpos : 0 < (multiplier σ γ : ℝ) := by
    let T := pointMatrices D C γ C.distinguished
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root T.charpoly (by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact_mod_cast (Nat.zero_lt_of_lt D.rank_gt_one).ne')
    have hroot := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr hz
    have hn := he C.distinguished z hroot
    exact lt_of_le_of_ne (hn ▸ Complex.normSq_nonneg z) (multiplier σ γ).ne_zero.symm
  have hν : (multiplier σ g : ℝ) = 1 := by
    change (multiplier σ ((scalarPoint σ (scale σ γ))⁻¹ * γ) : ℝ) = 1
    rw [map_mul, map_inv, multiplier_scalarPoint, Units.val_mul, Units.val_inv_eq_inv_val]
    change ((Real.sqrt |(multiplier σ γ : ℝ)|) ^ 2)⁻¹ * (multiplier σ γ : ℝ) = 1
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos, inv_mul_cancel₀ (multiplier σ γ).ne_zero]
  have hroots (τ : E →+* ℝ) :
      (pointMatrices D C g⁻¹ τ).charpoly.roots =
        (pointMatrices D C g τ).charpoly.roots.map (fun z => z⁻¹) := by
    let U := pointMatrixUnitAt D C g τ
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) = pointMatrices D C g τ :=
      pointMatrixUnitAt_val D C g τ
    have hi : pointMatrices D C g⁻¹ τ = (pointMatrices D C g τ)⁻¹ := by
      rw [← hU, ← Matrix.coe_units_inv]
      calc
        pointMatrices D C g⁻¹ τ =
            pointMatrices D C g⁻¹ τ * (U.val * U⁻¹.val) := by simp
        _ = U⁻¹.val := by rw [← mul_assoc, hU, pointMatrices_inv_mul D C, one_mul]
    rw [hi]
    exact Langlands.BaseChange.roots_charpoly_inv_of_splits _ (hU ▸ U.isUnit)
      (IsAlgClosed.splits _)
  change IsRegularSemisimple D C g⁻¹ ∧ IsElliptic D C g⁻¹
  constructor
  · intro τ
    rw [hroots, Multiset.nodup_map_iff_of_injective inv_injective]
    let z : ℂ := ↑((scale σ γ : ℝ)⁻¹)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ γ).ne_zero)
    change (pointMatrices D C (normalized σ γ).val τ).charpoly.roots.Nodup
    rw [pointMatrices_normalized, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (z • pointMatrices D C γ τ).charpoly.roots.Nodup
    rw [BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hz,
      Polynomial.roots_scaleRoots _ hz.isUnit, Multiset.nodup_map_iff_of_injective
        (mul_right_injective₀ hz)]
    exact hγ τ
  · intro τ z hz
    rw [hroots] at hz
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
    rw [Complex.normSq_inv, map_inv, Units.val_inv_eq_inv_val, hν,
      normSq_root_normalized_of_isElliptic D C he hq]

/-- Local absolute integrability, compact bounds for the absolute conjugacy averages,
and continuity of the signed average yield the regular elliptic orbital formula for
an inverse coefficient with the Hilbert space normalization. -/
def HarrisNormOneEllipticCharacterComparisonStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (v : P.Space) (d : ℝ) (Θ : G → ℂ),
    P.IsUnitaryOnNormOne → 0 < d → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    let a := fun (x : P.Space) (g : G₁) => ⟪v, P.action g.val⁻¹ x⟫_ℂ
    (∀ x y, Integrable (fun g => ⟪a x g, a y g⟫_ℂ) μ ∧
      (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ) →
    let b := fun (g : G₁) => (d : ℂ) * a v g
    let V : Set G₁ := {y | IsRegularSemisimple D C y.val ∧ IsElliptic D C y.val}
    let k := fun (x y : G₁) => b (x⁻¹ * y⁻¹ * x)
    (∀ y ∈ V, Integrable (fun x => k x y) μ) →
    (∀ K ⊆ V, IsCompact K → ∃ M : ℝ, ∀ y ∈ K, (∫ x, ‖k x y‖ ∂μ) ≤ M) →
    ContinuousOn (fun y => ∫ x, k x y ∂μ) V →
    ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
    ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
      Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b) O.quotient ∧
      orbitalIntegral (normalized σ γ) O.quotient b =
        Θ ((normalized σ γ).val⁻¹) / ((O.centralizer Set.univ).toReal : ℂ)

set_option maxHeartbeats 1300000 in
theorem harrisNormOneEllipticCharacterComparison :
    HarrisNormOneEllipticCharacterComparisonStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ P v d Θ hunit hd hχ hΘ a hpair b V k hint hbound hcont
  let := hμ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let B (y : G₁) : ℂ := ∫ x, k x y ∂μ
  have hχc : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) := by
    have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
    exact Units.continuous_val.comp ((P.continuous_centralCharacter D C hχ).comp hs)
  have hb : Continuous b := by
    change Continuous fun g : G₁ => (d : ℂ) * ⟪v, P.action g.val⁻¹ v⟫_ℂ
    exact continuous_const.mul (continuous_const.inner
      (P.continuous_action.comp ((continuous_subtype_val.inv).prodMk continuous_const)))
  have hk : Continuous (Function.uncurry k) :=
    hb.comp ((continuous_fst.inv.mul continuous_snd.inv).mul continuous_fst)
  have hV : IsOpen V := harrisNormOneRegularEllipticOpen D C
  have hΘV : ContinuousOn (fun y : G₁ => Θ y.val) V :=
    hΘ.1.comp continuous_subtype_val.continuousOn (fun _ hy => hy.1)
  have heq : EqOn B (fun y : G₁ => Θ y.val) V := by
    have he := eqOn_zero_of_integral_normOneTest_eq_zero D C χ hχc μ hV
      (hcont.sub hΘV) ?_
    intro y hy
    exact sub_eq_zero.mp (he hy)
    intro f hfV
    let F (y : G₁) := f.toFun y.val
    let L (x y : G₁) := F y * k x y
    have hF : Continuous F :=
      (continuous_of_isSmoothReal σ f.smooth).comp continuous_subtype_val
    have hL : Continuous (Function.uncurry L) := (hF.comp continuous_snd).mul hk
    have hLi (y : G₁) : Integrable (fun x => L x y) μ := by
      by_cases hy : y ∈ tsupport F
      · exact (hint y (hfV hy)).const_mul _
      · simp [L, image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨M, hM⟩ := hbound (tsupport F) hfV f.compact
    have hi : Integrable (Function.uncurry L) (μ.prod μ) := by
      refine (integrable_prod_iff' hL.aestronglyMeasurable).mpr ⟨ae_of_all _ hLi, ?_⟩
      have hmajor : Integrable (fun y => max M 0 * ‖F y‖) μ :=
        (hF.integrable_of_hasCompactSupport f.compact).norm.const_mul (max M 0)
      refine hmajor.mono' hL.aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
      filter_upwards with y
      change ‖∫ x, ‖L x y‖ ∂μ‖ ≤ max M 0 * ‖F y‖
      have hLnorm : (∫ x, ‖L x y‖ ∂μ) = ‖F y‖ * (∫ x, ‖k x y‖ ∂μ) := by
        simp only [L, norm_mul, integral_const_mul]
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), hLnorm, mul_comm (max M 0)]
      by_cases hy : y ∈ tsupport F
      · exact mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hB (y : G₁) : (∫ x, L x y ∂μ) = F y * B y := integral_const_mul _ _
    have hiB : Integrable (fun y => F y * B y) μ :=
      (hi.swap.integral_prod_left).congr (ae_of_all μ hB)
    obtain ⟨hiΘ, htrace⟩ := hΘ.2.2 f
    have ht := (harrisNormOneCoefficientTraceAverage D C μ P v d hunit hd hpair
      f.toFun _ htrace).2.2
    have hmatch : (∫ y, F y * B y ∂μ) = ∫ y : G₁, f.toFun y.val * Θ y.val ∂μ :=
      (integral_congr_ae (ae_of_all μ fun y => (hB y).symm)).trans
        ((integral_integral_swap hi).symm.trans ht)
    change (∫ y : G₁, F y * (B y - Θ y.val) ∂μ) = 0
    simp_rw [mul_sub]
    rw [integral_sub hiB hiΘ, hmatch, sub_self]
  intro γ hγ he c O
  let y := (normalized σ γ)⁻¹
  have hy : y ∈ V := mem_regularElliptic_normalized_inv D C hγ he
  have hki : Integrable (fun x : G₁ => b (x⁻¹ * normalized σ γ * x)) μ := by
    simpa only [k, y, inv_inv] using hint y hy
  have hky : (∫ x : G₁, b (x⁻¹ * normalized σ γ * x) ∂μ) =
      Θ ((normalized σ γ).val⁻¹) := by
    simpa only [B, k, y, inv_inv, Subgroup.coe_inv] using heq hy
  have hWeil := harrisRegularEllipticConjugacyAverage D C μ hμ γ hγ he c O b hb
  refine ⟨hWeil.1.mp hki, ?_⟩
  obtain ⟨_, hpos⟩ :=
    harrisRegularEllipticSliceCentralizerVolume D C γ hγ he O.centralizer O.haar
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr
  rw [← hky, hWeil.2, Algebra.smul_def, mul_comm]
  rfl

end Langlands.Shimura.KottwitzReal
