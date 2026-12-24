import Langlands.Stabilization.Ordinary.Local.FullPlaceInsertion
import Langlands.Stabilization.Ordinary.Local.TorusNormVanishing
import Langlands.Global.Arithmetic.SUnitIdeleTopology
import Mathlib.Topology.LocallyConstant.Basic

/-! # Valuation coordinates for boundedness outside the split places -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]

/-- Finite places upstairs at which the boundedness condition is imposed. -/
def Outside (V : Finset (FinitePlace F)) (w : FinitePlace E) : Prop :=
  w.under (𝓞 F) ∉ V ∧ ¬SplitsCompletelyAt (N := E) (w.under (𝓞 F))

/-- The local valuation exponent with coefficients in the lifted integers. -/
def exponent (w : FinitePlace E) :
    (relativeIdeleRepresentation F E).V →ₗ[IntegralScalar.{u}] IntegralScalar.{u} where
  toFun x := ⟨Multiplicative.toAdd (ideleExponent w (@Additive.toMul (Ideles E) x))⟩
  map_add' x y := by
    change ULift.up (Multiplicative.toAdd (ideleExponent w
      ((@Additive.toMul (Ideles E) x) * (@Additive.toMul (Ideles E) y)))) = _
    rw [map_mul]
    rfl
  map_smul' r x := by
    change ULift.up (Multiplicative.toAdd (ideleExponent w ((@Additive.toMul (Ideles E) x) ^ r.down))) = _
    rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
    rfl

variable (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))

/-- Apply the local exponent on the idèle factor, with values in the cocharacters. -/
def valuation (w : FinitePlace E) : (adelic D).V →ₗ[IntegralScalar.{u}] D.V :=
  (TensorProduct.lid IntegralScalar.{u} D.V).toLinearMap.comp
    (TensorProduct.map (exponent (F := F) w) (LinearMap.id (M := D.V)))

/-- All the cocharacter-valued exponents outside `V` at nonsplit places. -/
def outsideValues (V : Finset (FinitePlace F)) :
    (adelic D).ρ.invariants →+ ({w : FinitePlace E // Outside V w} → D.V) where
  toFun x w := valuation D w.1 x.val
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun _ => map_add _ x.val y.val

end TorusNorm

open TorusNorm

/-- Valuations give locally constant coordinates of adelic norms. They suppress
both the allowed approximation errors and insertions at the distinguished places. -/
def TorusValuationsStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)),
    (∀ d : D, IsLocallyConstant (fun x : Ideles E =>
      outsideValues D V (normToInvariants (adelic D) (TorusNorm.pure D x d)))) ∧
    (∀ (S : Finset (FinitePlace E)) (x : Ideles E), away V S x → ∀ d : D,
      outsideValues D V (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0) ∧
    (∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M), P.v ∈ V →
      ∀ y : (M ⊗ D).ρ.invariants, outsideValues D V (insertTensor D P.inclusion y) = 0)

end Langlands.Stabilization.Ordinary.Local
