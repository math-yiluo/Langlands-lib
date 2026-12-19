import Langlands.GaloisCohomology.Local.CupSymbol
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.ClassFieldTheory.Local.SpectralUnramifiedInvariant
import Langlands.ClassFieldTheory.Local.CyclicClass

/-! # The inflated fundamental class and the unramified carry class -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.ArithmeticTorusCarry

open CategoryTheory groupCohomology Langlands.ClassFieldTheory.Local
open Langlands.GaloisCohomology.Local Langlands.BrauerComparison Langlands.GaloisCohomology
open Langlands.LocalGalois.Separable

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

/-- Inflation to a larger finite Galois stage does not change the finite invariant. -/
theorem finiteInvariant_relativeInflation
    (E L : Type u) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [Algebra E Ω] [Algebra L Ω] [IsScalarTower F E Ω]
    [IsScalarTower F L Ω] [IsScalarTower E L Ω]
    [FiniteDimensional F E] [IsGalois F E] [FiniteDimensional F L] [IsGalois F L]
    (x : relativeCohomology F E 2) :
    finiteInvariant F L Ω (relativeInflation F E L 2 x) = finiteInvariant F E Ω x := by
  simp only [finiteInvariant, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [relativeToContinuous_tower]

/-- The finite invariant of the carry class of a finite unramified stage. -/
theorem finiteInvariant_cyclicClass (U : IntermediateField F Ω) [FiniteDimensional F U]
    [IsGalois F U] [NeZero (Module.finrank F U)] (hU : ArithmeticUnramified F U) (π : Fˣ) :
    finiteInvariant F U Ω (cyclicClass F U (finiteUnramifiedCyclicCoordinate F U hU).toMonoidHom π) =
      rationalClass ((normalizedUnitOrder F (.ofMul π) : ℚ) / Module.finrank F U) := by
  change invariant F Ω ((unitsModuleContinuousEquiv F Ω 2).symm
    (relativeToContinuous F U Ω 2 _)) = _
  rw [unitsModuleContinuousEquiv_symm_relativeToContinuous, invariant_unramified F Ω U hU,
    spectralUnramifiedInvariant_cyclicClass]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Inflation of a carry class is the carry class of the composed character. -/
theorem relativeInflation_cyclicClass (U L : Type u) [Field U] [Field L] [Algebra F U]
    [Algebra F L] [Algebra U L] [IsScalarTower F U L] [Normal F U] {n : ℕ} [NeZero n]
    (χ : Gal(U/F) →* Multiplicative (ZMod n)) (π : Fˣ) :
    relativeInflation F U L 2 (cyclicClass F U χ π) =
      cyclicClass F L (χ.comp (AlgEquiv.restrictNormalHom U)) π := by
  simp only [cyclicClass, relativeInflation]
  rw [H2π_comp_map_apply]
  congr 1
  apply Subtype.ext
  funext gh
  change (inflationCoefficients F U L).hom
    (cyclicCarry _ _ • baseUnit F U π) = cyclicCarry _ _ • baseUnit F L π
  rw [map_nsmul]
  congr 1
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply F U L (π : F)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Inflation of a cocycle class is the class of the inflated cocycle. -/
theorem relativeInflation_H2π (E L : Type u) [Field E] [Field L] [Algebra F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Normal F E]
    (a : cocycles₂ (unitsRepresentation F E)) :
    relativeInflation F E L 2 (H2π _ a) =
      H2π _ (mapCocycles₂ (AlgEquiv.restrictNormalHom E) (inflationCoefficients F E L) a) := by
  simp only [relativeInflation]
  rw [H2π_comp_map_apply]

/-- The inflated fundamental cocycle differs from the inflated carry cocycle of a
uniformizer by a coboundary. -/
theorem exists_carry_correction
    (E L : Type u) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] [Algebra E Ω] [Algebra L Ω] [IsScalarTower F E Ω]
    [IsScalarTower F L Ω] [IsScalarTower E L Ω]
    [FiniteDimensional F E] [IsGalois F E] [FiniteDimensional F L] [IsGalois F L]
    (U : IntermediateField F Ω) [FiniteDimensional F U] [IsGalois F U]
    [NeZero (Module.finrank F U)] [Algebra U L] [IsScalarTower F U L] [IsScalarTower U L Ω]
    (hU : ArithmeticUnramified F U) (hdeg : Module.finrank F U = Module.finrank F E)
    (a : cocycles₂ (unitsRepresentation F E))
    (ha : finiteInvariant F E Ω (H2π _ a) = rationalClass (1 / (Module.finrank F E : ℚ)))
    (π : Fˣ) (hπ : normalizedUnitOrder F (.ofMul π) = 1) :
    ∃ β : Gal(L/F) → unitsRepresentation F L, ∀ h₁ h₂ : Gal(L/F),
      (inflationCoefficients F E L).hom
          (a (AlgEquiv.restrictNormalHom E h₁, AlgEquiv.restrictNormalHom E h₂)) -
        cyclicCarry
          ((finiteUnramifiedCyclicCoordinate F U hU) (AlgEquiv.restrictNormalHom U h₁)).toAdd
          ((finiteUnramifiedCyclicCoordinate F U hU) (AlgEquiv.restrictNormalHom U h₂)).toAdd •
          baseUnit F L π =
      (unitsRepresentation F L).ρ h₁ (β h₂) - β (h₁ * h₂) + β h₁ := by
  have h₁ : finiteInvariant F L Ω (relativeInflation F E L 2 (H2π _ a)) =
      finiteInvariant F L Ω (relativeInflation F U L 2
        (cyclicClass F U (finiteUnramifiedCyclicCoordinate F U hU).toMonoidHom π)) := by
    rw [finiteInvariant_relativeInflation, finiteInvariant_relativeInflation, ha,
      finiteInvariant_cyclicClass, hπ, hdeg]
    simp
  have h₂ := finiteInvariant_injective F L Ω h₁
  rw [relativeInflation_H2π, relativeInflation_cyclicClass, cyclicClass, H2π_eq_iff] at h₂
  obtain ⟨β, hβ⟩ := h₂
  refine ⟨β, fun h₁ h₂ => ?_⟩
  exact (congrFun hβ (h₁, h₂)).symm

end Langlands.Endoscopy.Weighted.ArithmeticTorusCarry
