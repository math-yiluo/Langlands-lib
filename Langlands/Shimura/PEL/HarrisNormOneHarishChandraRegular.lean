import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Regular semisimple Harris points are regular in the norm-one Lie group

A regular semisimple point of the real Harris group has a norm-one representative that is
regular in the sense of Harish-Chandra in the norm-one Lie group. -/

noncomputable section

open Polynomial Module NumberField Algebra
open Langlands.Archimedean Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis.UnitConjugation

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- For mutually inverse `a` and `b`, the generalized eigenspace of the conjugation
`X ↦ a X b` for the eigenvalue `1` is the generalized eigenspace of `ad a` for `0`:
conjugation minus the identity is `ad a` followed by the invertible right multiplication by
`b`, and the two factors commute. -/
theorem maxGenEigenspace_conj_one_eq {a b : A} (hab : a * b = 1) (hba : b * a = 1) :
    Module.End.maxGenEigenspace (LinearMap.mulLeft K a ∘ₗ LinearMap.mulRight K b) 1 =
      Module.End.maxGenEigenspace (adjointEndomorphism K a) 0 := by
  have hdef : LinearMap.mulLeft K a ∘ₗ LinearMap.mulRight K b - (1 : K) • 1 =
      LinearMap.mulRight K b * adjointEndomorphism K a := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, one_smul, Module.End.one_apply, Module.End.mul_apply,
      adjointEndomorphism_apply]
    rw [sub_mul, mul_assoc, mul_assoc, hab, mul_one]
  have hcomm : Commute (LinearMap.mulRight K b) (adjointEndomorphism K a) := by
    refine LinearMap.ext fun X => ?_
    change (a * X - X * a) * b = a * (X * b) - X * b * a
    simp only [sub_mul, mul_assoc, hab, hba, mul_one]
  have hk (k : ℕ) : b ^ k * a ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc b, hba, one_mul, ih]
  have hinj (k : ℕ) : Function.Injective (LinearMap.mulRight K b ^ k) := by
    rw [LinearMap.pow_mulRight]
    intro X Y h
    have h' : X * b ^ k * a ^ k = Y * b ^ k * a ^ k := congrArg (· * a ^ k) h
    simpa only [mul_assoc, hk, mul_one] using h'
  ext X
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, hdef, hcomm.mul_pow,
    Module.End.mul_apply]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hinj k (by rw [hk, map_zero])⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, map_zero]⟩

/-- Scaling by a nonzero scalar does not change the multiplicity of the eigenvalue `0` of
`ad X`. -/
theorem natTrailingDegree_charpoly_adjointEndomorphism_smul [FiniteDimensional K A]
    {c : K} (hc : c ≠ 0) (X : A) :
    (adjointEndomorphism K (c • X)).charpoly.natTrailingDegree =
      (adjointEndomorphism K X).charpoly.natTrailingDegree := by
  have hsmul : adjointEndomorphism K (c • X) = c • adjointEndomorphism K X := by
    refine LinearMap.ext fun Y => ?_
    change c • X * Y - Y * (c • X) = c • (X * Y - Y * X)
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have heq : Module.End.maxGenEigenspace (adjointEndomorphism K (c • X)) 0 =
      Module.End.maxGenEigenspace (adjointEndomorphism K X) 0 := by
    ext Y
    simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, hsmul, _root_.smul_pow,
      LinearMap.smul_apply, smul_eq_zero, pow_eq_zero_iff', hc, ne_eq, false_and, false_or]
  rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, ← LinearMap.finrank_maxGenEigenspace_zero_eq,
    heq]

/-- A regular semisimple element of `GL_n` over an algebraically closed field is regular in
the matrix algebra: the eigenvalue `0` of `ad g` has multiplicity `n`. -/
theorem natTrailingDegree_charpoly_adjointEndomorphism_of_nodup {F : Type*} [Field F]
    [IsAlgClosed F] {n : ℕ} (g : Langlands.GeneralLinear n F)
    (hg : (g : Matrix (Fin n) (Fin n) F).charpoly.roots.Nodup) :
    (adjointEndomorphism F (g : Matrix (Fin n) (Fin n) F)).charpoly.natTrailingDegree = n := by
  have hsep : Langlands.JacquetLanglands.IsRegularSemisimple g :=
    (nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
      (IsAlgClosed.splits _)).mp hg
  have hW : Langlands.BaseChange.weylDiscriminant g ≠ 0 := by
    have h := Langlands.BaseChange.det_ordinaryWeylDifferential g hsep
    exact h.2 ▸ h.1.ne_zero
  have hdet : (g : Matrix (Fin n) (Fin n) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hη : (g : Matrix (Fin n) (Fin n) F) ∈ regularSet F (Matrix (Fin n) (Fin n) F) := by
    change adjointEta F _ ≠ 0
    rw [Langlands.BaseChange.adjointEta_generalLinear_eq g hsep]
    exact mul_ne_zero hW (pow_ne_zero _ hdet)
  rw [(mem_regularSet_iff F _).mp hη]
  exact Langlands.BaseChange.lieAlgebraRank_generalLinear F n

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤" => GroupLieAlgebra I₁ G₁

open scoped Matrix.Norms.Operator

local instance harishChandraRegularMatrixTopology : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

local instance harishChandraRegularChartedSpace : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
local instance harishChandraRegularLieGroup : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
local instance harishChandraRegularLieGroupThree : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
local instance harishChandraRegularCompleteSpace : CompleteSpace ↥𝔧 :=
  FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The dimension of the generalized `1`-eigenspace of the tangent adjoint operator of a
norm-one point is the multiplicity of the eigenvalue `0` of `ad` of its matrix tuple in the
complex algebra `∏_τ M_n(ℂ)`. -/
theorem adjointGeneralizedFixedDimension_normOne (x : G₁) :
    adjointGeneralizedFixedDimension I₁ x =
      (adjointEndomorphism ℂ (normOneMatrixRealization D C x)).charpoly.natTrailingDegree := by
  have : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ ↥𝔧)
  let f := (groupTangentConjugation I₁ x).toLinearMap
  let e := (normOneComplexTangentEquiv D C).toLinearEquiv
  let u := normOneMatrixRealization D C x
  let u' := normOneMatrixRealization D C x⁻¹
  have hconj : e.conj (f.baseChange ℂ) = LinearMap.mulLeft ℂ u ∘ₗ LinearMap.mulRight ℂ u' := by
    refine LinearMap.ext fun Y => ?_
    rw [LinearEquiv.conj_apply_apply]
    have h := normOneComplexTangentEquiv_conjugation D C x (e.symm Y)
    change e (f.baseChange ℂ (e.symm Y)) = u * (Y * u')
    rw [← mul_assoc]
    change normOneComplexTangentEquiv D C (f.baseChange ℂ (e.symm Y)) = _
    rw [h]
    change u * e (e.symm Y) * u' = _
    rw [LinearEquiv.apply_symm_apply]
  have huu' : u * u' = 1 := by
    change normOneMatrixRealization D C x * normOneMatrixRealization D C x⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hu'u : u' * u = 1 := by
    change normOneMatrixRealization D C x⁻¹ * normOneMatrixRealization D C x = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  unfold adjointGeneralizedFixedDimension
  change finrank ℝ (Module.End.maxGenEigenspace f 1) = _
  rw [LinearMap.finrank_maxGenEigenspace_eq,
    eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, map_one,
    ← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj e, hconj,
    ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_conj_one_eq huu' hu'u, LinearMap.finrank_maxGenEigenspace_zero_eq]

/-- For a regular semisimple point of the real group, the multiplicity of `0` for `ad` of
the matrix tuple of its norm-one representative is the rank `n·[E:ℚ]` of `∏_τ M_n(ℂ)`. -/
theorem natTrailingDegree_adjoint_normalized {γ : G} (hγ : IsRegularSemisimple D C γ) :
    (adjointEndomorphism ℂ (normOneMatrixRealization D C (normalized σ γ))).charpoly.natTrailingDegree =
      lieAlgebraRank ℂ M := by
  rw [(regularMatrixProduct ℂ M I (fun _ => n) AlgEquiv.refl).1, adjointZeroMultiplicity_pi]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hc : ((scale σ γ : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale σ γ).ne_zero)
  have hpoint : normOneMatrixRealization D C (normalized σ γ) τ =
      ((scale σ γ : ℝ)⁻¹ : ℂ) • (pointMatrixUnitAt D C γ τ : Matrix (Fin n) (Fin n) ℂ) := by
    change pointMatrices D C (normalized σ γ).val τ = _
    rw [pointMatrices_normalized, pointMatrixUnitAt_val, ← Complex.ofReal_inv,
      Complex.coe_smul]
  rw [hpoint, natTrailingDegree_charpoly_adjointEndomorphism_smul hc]
  exact natTrailingDegree_charpoly_adjointEndomorphism_of_nodup _ (hγ τ)

/-- The norm-one representative of a regular semisimple point of the real group is regular
in the sense of Harish-Chandra in the norm-one Lie group. -/
theorem isHarishChandraRegular_normalized {γ : G} (hγ : IsRegularSemisimple D C γ) :
    IsHarishChandraRegular I₁ (normalized σ γ) := by
  intro y
  rw [adjointGeneralizedFixedDimension_normOne, adjointGeneralizedFixedDimension_normOne,
    natTrailingDegree_adjoint_normalized D C hγ]
  exact lieAlgebraRank_le ℂ _

end Langlands.Shimura.KottwitzReal
