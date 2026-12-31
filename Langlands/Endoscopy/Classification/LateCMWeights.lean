import Langlands.Endoscopy.Classification.LateCMExtension
import Langlands.Automorphic.IsobaricComplexPlaceParameter

/-! # Variation of CM weights in the selected complex coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.LocalFactor.Archimedean
open NumberField (IsCMField)

universe u

/-- At every infinite place the radial exponent is zero and variation by the
conjugation ratios changes the angular weight by twice the corresponding power. -/
def LateCMWeightsStatement : Prop :=
  ∀ (E : Type u) [Field E] [NumberField E] [IsCMField E]
    (χ χ' : HeckeCharacter E) (k : InfinitePlace E → ℤ),
    HeckeCharacter.comap (IsCMField.complexConj E).toRingEquiv χ = χ⁻¹ →
    (∀ z, χ'.atInfinity z = χ.atInfinity z * ∏ t : InfinitePlace E, Late.angle t z ^ k t) →
    ∀ v : {t : InfinitePlace E // t.IsComplex}, ∀ d d' : ComplexCharacterData,
      χ.HasComplexPlaceParameter v d → χ'.HasComplexPlaceParameter v d' →
      d.exponent = 0 ∧ d'.exponent = 0 ∧ d'.weight = d.weight + 2 * k v.val

end Langlands.Endoscopy.Classification
