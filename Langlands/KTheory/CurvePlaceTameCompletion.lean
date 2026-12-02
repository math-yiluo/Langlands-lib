import Langlands.Global.CurvePlaceCompletionLocalField
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.KTheory.CurvePlaceTameSymbol
import Langlands.KTheory.HilbertTameResidue

/-! # Compatibility of tame residue with completion at a curve place -/

noncomputable section

open IsDedekindDomain IsLocalRing Langlands.Global Langlands.Global.AdelicFunctoriality
  Langlands.ClassFieldTheory.Local ValuativeRel
open scoped WithZero

namespace Langlands.KTheory

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  (v : AlgebraicCurve.Place k F)

private theorem curvePlaceCompletion_discreteValuation :
    discreteLocalValuation (curvePlaceCompletion v) = Valued.v := by
  let w : Valuation (curvePlaceCompletion v) ℤᵐ⁰ := Valued.v
  exact valuation_eq_of_isEquiv_of_surjective
    (ValuativeRel.isEquiv (discreteLocalValuation (curvePlaceCompletion v)) w)
    (discreteLocalValuation_surjective _) (HeightOneSpectrum.valuedAdicCompletion_surjective F _)

/-- Reducing Milnor's signed quotient after completion gives the transport
of its reduction at the original place. -/
theorem curvePlaceTameSymbol_completion (a b : Fˣ) :
    let E := curvePlaceCompletion v
    let f := Units.map (algebraMap F E).toMonoidHom
    Units.map (curvePlaceValuativeResidueEquiv v).toMonoidHom (curvePlaceTameSymbol v a b) =
      Units.map (discreteResidueEquiv E).toMonoidHom
        (tameSymbol (discreteLocalValuation E) (f a) (f b)) := by
  let E := curvePlaceCompletion v
  let f := Units.map (algebraMap F E).toMonoidHom
  have horder (x : Fˣ) :
      valuationOrder (discreteLocalValuation E) (f x) = v.ord (x : F) := by
    rw [← valuationOrder_adicValuation]
    unfold valuationOrder
    rw [curvePlaceCompletion_discreteValuation v]
    change -WithZero.log (Valued.v (algebraMap F E (x : F))) = _
    simp only [E, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rfl
  apply Units.ext
  change curvePlaceValuativeResidueEquiv v (curvePlaceTameSymbol v a b : v.ResidueField) =
    discreteResidueEquiv E (tameSymbol (discreteLocalValuation E) (f a) (f b) : _)
  rw [coe_curvePlaceTameSymbol, curvePlaceValuativeResidueEquiv_residue]
  apply congrArg (residue 𝒪[E])
  apply Subtype.ext
  change algebraMap F E
      ((-1 : F) ^ (v.ord (a : F) * v.ord (b : F)) *
        (a : F) ^ v.ord (b : F) * (b : F) ^ (-v.ord (a : F))) =
    ((tameSymbolUnit (discreteLocalValuation E) (f a) (f b) : Eˣ) : E)
  rw [val_tameSymbolUnit, horder a, horder b]
  simp only [map_mul, map_zpow₀, map_neg, map_one]
  rfl

end Langlands.KTheory
