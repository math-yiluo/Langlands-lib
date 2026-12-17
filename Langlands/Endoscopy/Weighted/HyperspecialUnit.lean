import Langlands.Endoscopy.Weighted.IntegralNormalizationProof
import Langlands.Endoscopy.ActionOrbital
import Langlands.LocalField.ResidueNormalization
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The normalized hyperspecial unit in a weighted Lie orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction ActionOrbital
open scoped NNReal ENNReal

universe u v w z s l

/-- Mass of the hyperspecial subgroup for a reductive special fibre of
dimension `d` with `n` rational points over the field of order `q`. -/
def hyperspecialMass (q n d : ℕ) : ℝ≥0 := n / (NNReal.sqrt q) ^ d

theorem hyperspecialMass_pos {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (d : ℕ) :
    0 < hyperspecialMass q n d :=
  div_pos (Nat.cast_pos.mpr hn) (pow_pos (NNReal.sqrt_pos.mpr (Nat.cast_pos.mpr hq)) _)

/-- Inflation of the constant function of value `a⁻¹` on the depth-zero
quotient, extended by zero outside the lattice `U`. -/
def facetUnit {X : Type*} (a : ℝ≥0) (U : Set X) : X → ℂ :=
  fun x => ((a⁻¹ : ℝ≥0) : ℂ) * unitTest U x

theorem orbitFunction_facetUnit (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (x : X) (a : ℝ≥0) (U : Set X) :
    orbitFunction G x (facetUnit a U) =
      fun t => ((a⁻¹ : ℝ≥0) : ℂ) * orbitFunction G x (unitTest U) t := by
  funext t
  exact Quotient.inductionOn t (fun _ => rfl)

/-- The masses on a set of original measure one determine the Haar multiplier. -/
theorem haar_eq_smul_of_mass {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {dg dg' : Measure G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure] [dg.Regular] [dg'.Regular]
    {K : Set G} {a : ℝ≥0} (h : dg K = 1) (h' : dg' K = (a : ℝ≥0∞)) :
    dg' = a • dg := by
  have he := Measure.isMulLeftInvariant_eq_smul_of_regular dg' dg
  have ha : Measure.haarScalarFactor dg' dg = a := by
    rw [he, Measure.smul_apply, h, ENNReal.smul_def, smul_eq_mul, mul_one] at h'
    exact ENNReal.coe_injective h'
  exact (ha ▸ he : dg' = a • dg)

/-- The reciprocal test cancels the ambient multiplier. -/
theorem normalizationFactor_unit {a : ℝ≥0} (ha : 0 < a) (h c : ℝ≥0) (r : ℝ) (d : ℕ) :
    normalizationFactor a h c a⁻¹ r d = (c : ℝ) / h * r ^ d := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [normalizationFactor, NNReal.coe_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (a : ℝ) * (a : ℝ)⁻¹ * ((c : ℝ) * (h : ℝ)⁻¹) * r ^ d := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha', one_mul]

section Lie

variable (F : Type s) [Field F] {L : Type l} [LieRing L] [LieAlgebra F L]

/-- Determinant of the endomorphism induced by `ad x` modulo its kernel. -/
def lieDiscriminant (x : L) : F :=
  let A := LieAlgebra.ad F L x
  LinearMap.det ((LinearMap.ker A).mapQ (LinearMap.ker A) A (by
    intro y hy
    change A y ∈ LinearMap.ker A
    rw [LinearMap.mem_ker.mp hy]
    exact Submodule.zero_mem _))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Half the discriminant exponent, using the absolute value with `|π| = q⁻¹`. -/
def lieDiscriminantFactor (x : L) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F x))

/-- The group acts on the Lie algebra on the left. The orbit test evaluates
at `g⁻¹ • x` and the square-root factor occurs outside the integral. -/
def weightedLieIntegral (G : Type z) [Group G] [MulAction G L] (x : L)
    [MeasurableSpace (LeftQuotient (stabilizer G x))]
    {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure (LeftQuotient (stabilizer G x))) (μ : Measure V) [μ.IsAddHaarMeasure]
    (Y : LeftQuotient (stabilizer G x) → I → V) (f : L → ℂ) : ℂ :=
  (lieDiscriminantFactor F x : ℂ) * arthurIntegral ν μ Y (orbitFunction G x f)

end Lie

/-- Replace the ambient and centralizer measures of mass one by measures of
masses `a` and `h`, using the reciprocal test. Keep track of the real Haar
multiplier `c` and a positive dilation `r` of the heights. -/
def HyperspecialUnitStatement : Prop :=
  ∀ {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type l} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G L] (x : L),
    let H := stabilizer G x
    IsClosed (H : Set G) →
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)]
      (dg dg' : Measure G) [dg.IsHaarMeasure] [dg'.IsHaarMeasure] [dg.Regular] [dg'.Regular]
      (dt dt' : Measure H) [dt.IsHaarMeasure] [dt'.IsHaarMeasure] [dt.Regular] [dt'.Regular]
      [dt.IsMulRightInvariant] [dt'.IsMulRightInvariant]
      (ν ν' : Measure (LeftQuotient H)),
      IsCompatible H dg dt ν → IsCompatible H dg' dt' ν' →
      ∀ (K : Subgroup G) (T : Subgroup H) (a h : ℝ≥0), 0 < a → 0 < h →
        dg (K : Set G) = 1 → dg' (K : Set G) = (a : ℝ≥0∞) →
        dt (T : Set H) = 1 → dt' (T : Set H) = (h : ℝ≥0∞) →
        ν' = (a / h) • ν ∧
        ∀ {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
          [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
          {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
          [MeasurableSpace W] [BorelSpace W]
          (μ : Measure V) [μ.IsAddHaarMeasure] (μ' : Measure W) [μ'.IsAddHaarMeasure]
          (e : V ≃ₗ[ℝ] W) (c : ℝ≥0) (r : ℝ), 0 < c → 0 < r → μ' = c • μ.map e →
          ∀ (Y : LeftQuotient H → I → V) (t : LeftQuotient H → W) (U : Set L),
            Integrable (arthurIntegrand μ Y (orbitFunction G x (unitTest U))) ν →
            let Y' := fun y i => t y + r • e (Y y i)
            Integrable (arthurIntegrand μ' Y' (orbitFunction G x (facetUnit a U))) ν' ∧
            weightedLieIntegral F G x ν' μ' Y' (facetUnit a U) =
              (((c : ℝ) / h * r ^ Module.finrank ℝ V : ℝ) : ℂ) *
                weightedLieIntegral F G x ν μ Y (unitTest U)

end Langlands.Endoscopy.Weighted
