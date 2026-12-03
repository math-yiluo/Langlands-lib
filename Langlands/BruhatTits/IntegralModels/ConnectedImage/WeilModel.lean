import Langlands.BruhatTits.IntegralModels.ConnectedImage.Integers
import Langlands.GroupScheme.Torus.WeilRestrictionIntegralModel

/-! # The integral Weil restriction of the multiplicative group in split coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building

namespace Langlands.BruhatTits.IntegralModels

namespace ConnectedImage

section CoordinateModel

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (B₀ : Type u) [CommRing B₀] [Algebra R B₀] [Module.Finite R B₀] [Module.Projective R B₀]
  (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]
  (I : Type u) [Fintype I] (e : K ⊗[R] B₀ ≃ₐ[K] (I → E))

private abbrev coordinateModel : IntegralModel R K
    (WeilGm.groupScheme (CommRingCat.of K) (I → E)) :=
  WeilGm.integralModel R K B₀ (I → E) e

private theorem mem_coordinateModel_integralPoints_iff
    (P : E → Prop)
    (hP : ∀ b : I → E, (∃ z : B₀ˣ, b = e (1 ⊗ₜ (z : B₀))) ↔ ∀ i, P (b i))
    (y : rationalPoints (WeilGm.groupScheme (CommRingCat.of K) (I → E))) :
    y ∈ (coordinateModel R K B₀ E I e).integralPoints ↔
      ∀ i, P ((WeilGm.rationalUnitsEquiv K (I → E) y : I → E) i) :=
  (WeilGm.mem_integralModel_integralPoints_iff R K B₀ (I → E) e y).trans
    (hP (WeilGm.rationalUnitsEquiv K (I → E) y))

end CoordinateModel

attribute [local instance 1500] Algebra.toModule Module.Projective.of_free Module.Free.of_divisionRing
attribute [local instance high] Function.algebra Pi.Function.module
  IntermediateField.instAlgebraSubtypeMem_1 IntermediateField.instModuleSubtypeMem_1
  ValuationSubring.instAlgebraSubtypeMem Valuation.HasExtension.instAlgebra_valuationSubring

section Model

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
  (I : Type u) [Fintype I] [DecidableEq I]

/-- `I → O_L` is a projective `O`-module, being free. -/
local instance piIntegersProjective :
    Module.Projective (fixedFieldIntegers F) (I → integers F L) :=
  Module.Projective.of_free

/-- The model `Res_{(I → O_L)/O} 𝔾ₘ` of `Res_{(I → L)/K} 𝔾ₘ`. -/
abbrev model : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
    (WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L)) :=
  @coordinateModel (fixedFieldIntegers F) (inertiaFixedField F)
    _ _ _ _ _ (I → integers F L) _ _ _ (piIntegersProjective F L I)
    L _ (IntermediateField.instAlgebraSubtypeMem_1 L) _ I _ (piTensorEquiv F L I)

private theorem piTensorEquiv_one (b : I → integers F L) :
    piTensorEquiv F L I (1 ⊗ₜ b) = fun i => (b i : L) := by
  funext i
  exact (piTensorEquiv_tmul F L I 1 b i).trans
    ((congrArg (· * (b i : L)) (map_one (algebraMap (inertiaFixedField F) L))).trans (one_mul _))

omit [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
  [Fintype I] [DecidableEq I] in
private theorem exists_integralUnit_iff (b : I → L) :
    (∃ u : (I → integers F L)ˣ, b = fun i => ((u : I → integers F L) i : L)) ↔
      ∀ i, intermediateValuation F L (b i) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact (isUnit_integers_iff F L _).mp (MulEquiv.piUnits u i).isUnit
  · intro h
    let w (i : I) : integers F L := ⟨b i, (mem_integers_iff F L _).mpr (h i).le⟩
    have hw (i : I) : IsUnit (w i) := (isUnit_integers_iff F L (w i)).mpr (h i)
    exact ⟨MulEquiv.piUnits.symm fun i => (hw i).unit, rfl⟩

private theorem exists_tensorUnit_iff (b : I → L) :
    (∃ z : (I → integers F L)ˣ, b = piTensorEquiv F L I (1 ⊗ₜ (z : I → integers F L))) ↔
      ∀ i, intermediateValuation F L (b i) = 1 :=
  (exists_congr fun z =>
    ⟨fun h => h.trans (piTensorEquiv_one F L I z),
      fun h => h.trans (piTensorEquiv_one F L I z).symm⟩).trans
    (exists_integralUnit_iff F L I b)

/-- A rational point of `Res_{(I → L)/K} 𝔾ₘ` is integral for the model exactly when all
coordinates of the corresponding unit of `I → L` have valuation one. -/
theorem mem_model_integralPoints_iff
    (y : rationalPoints (WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L))) :
    y ∈ (model F L I).integralPoints ↔
      ∀ i, intermediateValuation F L
        ((WeilGm.rationalUnitsEquiv (inertiaFixedField F) (I → L) y : I → L) i) = 1 := by
  simpa only [model] using
    (@mem_coordinateModel_integralPoints_iff (fixedFieldIntegers F) (inertiaFixedField F)
      _ _ _ _ _ (I → integers F L) _ _ _ (piIntegersProjective F L I)
      L _ (IntermediateField.instAlgebraSubtypeMem_1 L) _ I _ (piTensorEquiv F L I)
      (fun z => intermediateValuation F L z = 1) (exists_tensorUnit_iff F L I) y)

end Model

end ConnectedImage

end Langlands.BruhatTits.IntegralModels
