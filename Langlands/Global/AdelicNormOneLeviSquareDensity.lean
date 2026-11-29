import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # The inducing square density on the norm-one Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "M₁" => normOneSubgroup F M
local notation "QM" => NormOneRationalQuotient F M
local notation "μM" => normOneRationalQuotientHaarMeasure F M
local notation "incl" => fam.l J ≫ fam.p J
local notation "mG" => map F M G incl
local notation "κ" => compactHaarProbability F G K hKc

/-- The squared norm of an inducing function on a norm-one Levi point, integrated over the
compact right factor. -/
def normOneLeviSquareDensity (φ : A → ℂ) (m : M₁) : ℝ≥0∞ :=
  ∫⁻ k : K, ‖φ (mG m.val * k.val)‖ₑ ^ 2 ∂κ

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- The compact average of the squared values of a square-integrable inducing form
is measurable, rational-invariant and of finite total mass on the norm-one quotient. -/
def NormOneLeviSquareDensityStatement (φ : A → ℂ) : Prop :=
  IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ →
    Measurable (fam.normOneLeviSquareDensity J hKc φ) ∧
    (∀ q ∈ rationalNormOneSubgroup F M, ∀ m : M₁,
      fam.normOneLeviSquareDensity J hKc φ (q * m) = fam.normOneLeviSquareDensity J hKc φ m) ∧
    (∫⁻ q : QM, fam.normOneLeviSquareDensity J hKc φ q.out ∂μM) < ∞

/-- Measurability and rational invariance descend from the inducing form. Tonelli's
theorem identifies the total mass with its norm-one product square integral. -/
theorem normOneLeviSquareDensity_properties {φ : A → ℂ} :
    fam.NormOneLeviSquareDensityStatement J hKc rho hsmooth hcalc φ := by
  intro hφ
  have hcont : Continuous (fun z : M₁ × K => φ (mG z.1.val * z.2.val)) :=
    hφ.1.2.1.1.comp (((mG).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))
  refine ⟨(hcont.measurable.enorm.pow_const 2).lintegral_prod_right', ?_, ?_⟩
  · intro q hq m
    have hq' : q.val ∈ rationalSubgroup F M :=
      (rationalNormOneSubgroupInclusion F M ⟨q, hq⟩).property
    unfold normOneLeviSquareDensity
    congr 1
    funext k
    rw [Subgroup.coe_mul, map_comp_apply, map_comp_apply,
      form_rational_mul hφ.1.1 hq']
  have hI := (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hKc rho hsmooth hcalc
    hφ.1 hφ.2.1).mp hφ
  have hintegrand (z : K × QM) :
      ‖fam.normOneLeviSquare J φ z‖ₑ = ‖φ (mG (Quotient.out z.2).val * z.1.val)‖ₑ ^ 2 := by
    rw [normOneLeviSquare, map_comp_apply, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hh : AEMeasurable (fun z : K × QM => ‖φ (mG (Quotient.out z.2).val * z.1.val)‖ₑ ^ 2)
      (Measure.prod κ μM) := by
    simp_rw [← hintegrand]
    exact hI.aestronglyMeasurable.aemeasurable.enorm
  unfold normOneLeviSquareDensity
  rw [← lintegral_prod_symm _ hh]
  simpa only [hintegrand] using (hasFiniteIntegral_iff_enorm.mp hI.hasFiniteIntegral)

end Langlands.Global.StandardParabolicFamily
