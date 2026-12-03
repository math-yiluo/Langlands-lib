import Langlands.Algebra.ReducedNormScalarExtension
import Langlands.Automorphic.DivisionGlobalZetaFunctionalEquationStatement
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaInvariants
import Langlands.Global.AdelicLocalModularComparison
import Langlands.GroupScheme.CentralSimpleNormOne
import Langlands.Global.FiniteAlgebraAdelicCoordinates

/-! # Finite-place localization of the power of the adelic reduced norm -/

noncomputable section

open CategoryTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "b" => Module.finBasis F A

omit [NumberField F] in
private theorem characterUnits_reducedNorm (R : CommAlgCat (CommRingCat.of F))
    (g : GroupScheme.affinePoints Gₐ R) :
    characterUnits F Gₐ (CentralSimpleUnits.reducedNormHom F A) R g =
      reducedNormUnits F A R (FiniteAlgebraUnits.affinePointsEquiv b R g) :=
  CentralSimpleUnits.reducedNormHom_affine_points F A R g

/-- The absolute value of the reduced norm in the global zeta integral is the adelic norm of
its algebraic character. -/
theorem reducedNormAbs_eq_characterNorm (g : AdelicGroupPoints F Gₐ) :
    reducedNormAbs F A g =
      (((characterNorm F Gₐ (CentralSimpleUnits.reducedNormHom F A) g) : ℝ≥0) : ℝ) := by
  unfold reducedNormAbs
  change ((IdeleAbsoluteValue.full F
    (reducedNormUnits F A (Adeles F) (adelicUnitEquiv F A g)) : ℝ≥0) : ℝ) =
    ((IdeleAbsoluteValue.full F (characterUnits F Gₐ (CentralSimpleUnits.reducedNormHom F A)
      (CommAlgCat.of F (Adeles F)) g) : ℝ≥0) : ℝ)
  rw [characterUnits_reducedNorm]
  rfl

/-- The local reduced norm on finite group points, measured with the normalized completion norm. -/
def finiteReducedNormAbs (p : FinitePlace F) (g : PlaceGroupPoints F Gₐ (.inr p)) : ℝ :=
  ‖(reducedNormUnits F A (FiniteCompletion F p)
    (FiniteAlgebraAdelicCoordinates.localUnits b p g)).val‖

/-- Inserting a finite local point gives precisely its local norm. -/
theorem reducedNormAbs_ofPlace (p : FinitePlace F) (g : PlaceGroupPoints F Gₐ (.inr p)) :
    reducedNormAbs F A (ofPlace F Gₐ (.inr p) g) = finiteReducedNormAbs F A p g := by
  rw [reducedNormAbs_eq_characterNorm, characterNorm_ofPlace]
  change (((placeNorm F (.inr p) (characterUnits F Gₐ (CentralSimpleUnits.reducedNormHom F A)
      (placeCompletion F (.inr p)) g)) : ℝ≥0) : ℝ) = _
  rw [characterUnits_reducedNorm]
  rfl

/-- At the completion the local factor is the residue-normalized absolute value of the
reduced norm of the scalar-extended algebra. -/
theorem finiteReducedNormAbs_eq_normalizedAbs (p : FinitePlace F)
    (g : PlaceGroupPoints F Gₐ (.inr p)) :
    letI : Algebra.IsCentral (FiniteCompletion F p) (FiniteCompletion F p ⊗[F] A) :=
      isCentral_baseChange F A (FiniteCompletion F p)
    letI : IsSimpleRing (FiniteCompletion F p ⊗[F] A) :=
      isSimpleRing_baseChange F A (FiniteCompletion F p)
    finiteReducedNormAbs F A p g = (CompletionPadic.topologicalData p).normalizedAbs
      (GodementJacquet.SimpleAlgebra.reducedNormOf (FiniteCompletion F p)
        (FiniteAlgebraAdelicCoordinates.localUnits b p g).val) := by
  let K := FiniteCompletion F p
  let C : CSA F := ⟨AlgCat.of F A⟩
  let u := FiniteAlgebraAdelicCoordinates.localUnits b p g
  change ‖reducedNorm F A K u.val‖ = (CompletionPadic.topologicalData p).normalizedAbs
    (reducedNorm K (Brauer.baseChange K C) K (1 ⊗ₜ[K] u.val))
  rw [reducedNorm_baseChange]
  have he (x : K) : (CompletionPadic.padicField p).canonicalTopologicalData.normalizedAbs x =
      (CompletionPadic.topologicalData p).normalizedAbs x := by
    rw [PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree,
      PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree]
  rw [← he, RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm]

/-- For a fixed spectral parameter the power appearing in a global zeta integrand is a
multiplicative function on adelic units. -/
def reducedNormPowerHom (s : ℂ) : AdelicGroupPoints F Gₐ →* ℂ where
  toFun g := (reducedNormAbs F A g : ℂ) ^ s
  map_one' := by
    rw [reducedNormAbs_eq_characterNorm, map_one]
    simp
  map_mul' g h := by
    simp only [reducedNormAbs_eq_characterNorm, map_mul, Units.val_mul, NNReal.coe_mul,
      Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) s

/-- On a product of finitely many local insertions and another adelic point, the power of the
reduced norm is the product of those local powers and the power at the other point. -/
def DivisionZetaNormLocalizationStatement : Prop :=
  ∀ (S : Finset (FinitePlace F)) (z : ∀ p : FinitePlace F, PlaceGroupPoints F Gₐ (.inr p))
    (k : AdelicGroupPoints F Gₐ) (s : ℂ),
    (reducedNormAbs F A ((S.toList.map fun p => ofPlace F Gₐ (.inr p) (z p)).prod * k) : ℂ) ^ s =
      (∏ p ∈ S, (finiteReducedNormAbs F A p (z p) : ℂ) ^ s) * (reducedNormAbs F A k : ℂ) ^ s

/-- Apply the power homomorphism to a finite product and evaluate on each local insertion. -/
theorem divisionZetaNormLocalization : DivisionZetaNormLocalizationStatement F A := by
  intro S z k s
  let N := reducedNormPowerHom F A s
  change N ((S.toList.map fun p => ofPlace F Gₐ (.inr p) (z p)).prod * k) =
    (∏ p ∈ S, (finiteReducedNormAbs F A p (z p) : ℂ) ^ s) * N k
  rw [map_mul, map_list_prod, List.map_map, Finset.prod_map_toList]
  congr 1
  exact Finset.prod_congr rfl fun p _ => by
    change (reducedNormAbs F A (ofPlace F Gₐ (.inr p) (z p)) : ℂ) ^ s = _
    rw [reducedNormAbs_ofPlace]

end Langlands.Automorphic.DivisionZeta
