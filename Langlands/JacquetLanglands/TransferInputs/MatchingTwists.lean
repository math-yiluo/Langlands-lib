import Langlands.Algebra.ReducedCharpolyRegularElements
import Langlands.JacquetLanglands.Relation
import Langlands.Representation.Classification.ProductLeviCentralCharacter
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Twist.UnitaryModCenterProof
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Character twists at a matched pair of local groups -/

noncomputable section

namespace Langlands.JacquetLanglands

open BinaryElementary.Reduced CentralSimple Classification HarmonicAnalysis MeasureTheory
open scoped TensorProduct

universe u uV uW

section Norm

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- On a matching pair, determinant and reduced norm agree. -/
theorem Corresponds.determinant_eq_coefficientNorm {n : ℕ}
    {g : GeneralLinear n F} {g' : Dˣ} (h : Corresponds F D g g') :
    GeneralLinear.determinant g = coefficientNorm F D g' := by
  apply Units.ext
  change (g : Matrix (Fin n) (Fin n) F).det = reducedNorm F D F (1 ⊗ₜ[F] (g' : D))
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, h.2.2,
    reducedCharpoly_coeff_zero, ← h.eq_reducedDegree, ← mul_assoc, ← mul_pow]
  simp

/-- Restricted to scalar units, reduced norm is the reduced-degree power. -/
theorem coefficientNorm_scalar (a : Fˣ) :
    coefficientNorm F D (Units.map (algebraMap F D : F →* D) a) =
      a ^ reducedDegree F D := by
  apply Units.ext
  change reducedNorm F D F (1 ⊗ₜ[F] algebraMap F D (a : F)) =
    (a : F) ^ reducedDegree F D
  rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  exact reducedNorm_scalar F D F a

/-- Twisting on the division side by a character composed with reduced norm
multiplies the scalar character by its reduced-degree power. -/
theorem HasScalarCharacter.twist_coefficientNorm
    {V : Type uW} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Dˣ V}
    {ω : Fˣ →* ℂˣ}
    (hω : HasScalarCharacter ρ (Units.map (algebraMap F D : F →* D)) ω)
    (χ : Fˣ →* ℂˣ) :
    HasScalarCharacter (Langlands.twist (χ.comp (coefficientNorm F D)) ρ)
      (Units.map (algebraMap F D : F →* D)) (ω * χ ^ reducedDegree F D) := by
  intro a v
  change (χ (coefficientNorm F D (Units.map (algebraMap F D : F →* D) a)) : ℂ) •
    ρ (Units.map (algebraMap F D : F →* D) a) v =
      (((ω a * χ a ^ reducedDegree F D : ℂˣ) : ℂ)) • v
  rw [coefficientNorm_scalar, map_pow, hω, smul_smul, Units.val_mul, mul_comm]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- The reduced norm on the original unit group is continuous in the module topology. -/
theorem continuous_coefficientNorm : Continuous (coefficientNorm F D) := by
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  let b := Module.finBasis F D
  have hval : (fun x : Dˣ => (coefficientNorm F D x : F)) =
      fun x : Dˣ => MvPolynomial.eval (b.equivFun (x : D)) (reducedNormPolynomial F D b) := by
    funext x
    change reducedNorm F D F (1 ⊗ₜ[F] (x : D)) = _
    rw [reducedNorm_eq_polynomialValue F D b, ReducedNorm.polynomialValue,
      Algebra.algebraMap_self, MvPolynomial.eval₂_id, b.equivFun_apply]
    congr 2
    funext i
    rw [Module.Basis.baseChange_repr_tmul, smul_eq_mul, mul_one]
  rw [show Units.val ∘ coefficientNorm F D = _ from hval]
  exact (MvPolynomial.continuous_eval _).comp
    ((coordinateHomeomorph F D b).continuous.comp Units.continuous_val)

end Norm

section SquareIntegrable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Twisting by a unitary smooth character preserves square-integrability
for every Haar measure on the central quotient. -/
theorem IsSquareIntegrable.unitaryTwist {ρ : Representation ℂ (GeneralLinear n F) V}
    (hρ : IsSquareIntegrable ρ) (χ : GeneralLinear n F →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set (GeneralLinear n F))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    IsSquareIntegrable (Langlands.twist χ ρ) := by
  let _ := centralQuotientMeasurableSpace F n
  have _ := centralQuotientBorelSpace F n
  intro μ _
  exact isSquareIntegrableModCenter_unitaryTwist χ hχ hu μ (hρ μ)

end SquareIntegrable

end Langlands.JacquetLanglands
