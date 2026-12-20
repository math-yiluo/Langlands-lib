import Langlands.Endoscopy.GenericIntertwining.WeilDeligneProduct
import Langlands.Endoscopy.GenericIntertwining.ContragredientProductProof
import Langlands.Endoscopy.MonodromyGamma

/-! # Cancellation of the monodromy corrections under contragredience -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open CommonClosureWeilDeligne CommonClosureSpectral NonabelianSystem VirtualRepresentation
open Langlands.LocalFactor.WeilDeligne Langlands.Endoscopy.LocalFactor

universe u v

section Linear

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
  [FiniteDimensional ℂ X]

/-- Under the dual identification the scaled operators are inverse transposes. -/
private theorem det_scaled_pair (a b : Module.End ℂ X) (f : Module.End ℂ Y)
    (e : Y ≃ₗ[ℂ] Module.Dual ℂ X) (t z : ℂˣ)
    (hab : a * b = 1) (he : e.conj f = ((t : ℂ)⁻¹ • b).dualMap) :
    LinearMap.det ((z : ℂ) • -a) *
      LinearMap.det (((t : ℂ) * (z : ℂ)⁻¹) • -f) = 1 := by
  have hc : e.conj (((t : ℂ) * (z : ℂ)⁻¹) • -f) =
      ((z : ℂ)⁻¹ • -b).dualMap := by
    rw [map_smul, map_neg, he]
    ext ℓ x
    change (t : ℂ) * (z : ℂ)⁻¹ * -ℓ ((t : ℂ)⁻¹ • b x) = ℓ ((z : ℂ)⁻¹ • -b x)
    rw [map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul]
    field_simp
  have hd : LinearMap.det (((t : ℂ) * (z : ℂ)⁻¹) • -f) =
      LinearMap.det ((z : ℂ)⁻¹ • -b) := by
    rw [← LinearMap.det_dualMap ((z : ℂ)⁻¹ • -b), ← hc]
    exact (LinearMap.det_conj _ e).symm
  rw [hd, ← map_mul, smul_mul_assoc, mul_smul_comm, neg_mul_neg, hab, smul_smul,
    mul_inv_cancel₀ z.ne_zero, one_smul, map_one]

end Linear

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- The correction factors cancel, even where the corresponding Euler
polynomials vanish. -/
theorem quotientValue_mul_dual (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) (s : ℂ) :
    quotientValue F E A Φ s * quotientValue F E A.dual Φ (1 - s) = 1 := by
  have hn : ((normCharacter F E).toMonoidHom Φ.val : ℂ) = (residueCardinality F E : ℂ)⁻¹ := by
    change (normCharacter F E Φ.val : ℂ) = _
    rw [Φ.property, Units.val_inv_eq_inv_val]
    simp [residueCardinality, Weil.Local.residueCardinalityUnit, Weil.Local.cardinalityUnit]
  apply Units.ext
  rw [Units.val_mul, Units.val_one, quotientValue, quotientValue,
    quotientCorrectionValue_det, quotientCorrectionValue_det, spectralParameter_one_sub,
    Units.val_div_eq_div_val, coe_reflectionScale, div_eq_mul_inv, ← hn]
  apply det_scaled_pair _ (quotientOperator A (inertia F E) Φ.val⁻¹) _
    (quotientDualEquiv A _ (norm_inertia F E) (finiteInertia F E A hA))
  · unfold quotientOperator
    rw [← map_mul, mul_inv_cancel, map_one]
  · exact quotientDualEquiv_conj A _ (norm_inertia F E) (finiteInertia F E A hA) _

/-- Tate's product identity for a class with spectral parameter `s - 1/2`. -/
theorem reflected_weil_product (e : ReciprocityFamily F) (ε : Assignment.{u,v} F)
    (hε : IsSystem F e ε) (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1) (x : Virtual.{u,v} F E) (s : ℂ) :
    conditionalDeligneValue F e ε hε E ψ μ.val x s *
      conditionalDeligneValue F e ε hε E ψ μ.val (ExactGrothendieckGroup.continuousDual x) (1 - s) =
    ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E) x w := by
  have ht := contragredientProduct F e ε hε E ψ μ w hw (virtualTwist F E (s - 1/2) x)
  unfold conditionalLanglandsConstant conditionalDeligneValue at ht
  rw [continuousDual_virtualTwist, virtualTwist_add, virtualTwist_add,
    show (1/2 : ℂ) + (s - 1/2) = s by ring,
    show (1/2 : ℂ) + -(s - 1/2) = 1 - s by ring,
    determinant_virtualTwist_neg_one F e E w hw] at ht
  exact ht

theorem weilDeligneProduct : WeilDeligneProductStatement.{u,v} := by
  intro p _ F e ε hε E ψ μ w hw A B hA hB iso Φ s
  have hd : A.dual.toFiniteRepresentation.IsContinuous :=
    (FiniteRepresentation.isContinuous_dual_iff _).mpr hA
  rw [← conditionalEpsilonValue_eq_of_equiv F e ε hε E ψ μ.val hd hB iso Φ (1 - s),
    conditionalEpsilonValue, conditionalEpsilonValue, mul_mul_mul_comm,
    quotientValue_mul_dual F E A hA Φ s, mul_one]
  have he : underlyingClass F E A.dual hd =
      ExactGrothendieckGroup.continuousDual (underlyingClass F E A hA) :=
    (ExactGrothendieckGroup.continuousDual_ofRepresentation
      ⟨A.toFiniteRepresentation, hA⟩).symm
  rw [he]
  exact reflected_weil_product F E e ε hε ψ μ w hw _ s

end Langlands.Endoscopy.GenericIntertwining
