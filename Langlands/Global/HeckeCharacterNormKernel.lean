import Langlands.Global.HeckeCharacterFiniteOrder

/-! # Hecke characters whose kernel is the norm image

For an extension `E/F` of number fields, the predicate `η.HasNormKernel E` says that the
Hecke character `η` of `F` takes the value `1` exactly on the image of the idele-class norm
from `E` (Arthur--Clozel III.4, p.202). Such a character is trivial on norms and has finite
order.
-/

noncomputable section

universe uF uE

set_option autoImplicit false

namespace Langlands.Global.HeckeCharacter

variable {F : Type uF} [Field F] [NumberField F]

/-- The Hecke character `η` of `F` is trivial exactly on the image of the idele-class
norm from `E`: the character `η` of Arthur--Clozel III.4, p.202, "vanishing exactly on
`F^× N(𝔸_E^×)`". -/
def HasNormKernel (E : Type uE) [Field E] [NumberField E] [Algebra F E]
    (η : HeckeCharacter F) : Prop :=
  ∀ x : IdeleClasses F,
    η x = 1 ↔ x ∈ Set.range (AdelicFunctoriality.ideleClassNorm (K := F) (L := E))

variable {E : Type uE} [Field E] [NumberField E] [Algebra F E]

theorem HasNormKernel.isTrivialOnNorm {η : HeckeCharacter F} (h : η.HasNormKernel E) :
    η.IsTrivialOnNorm E :=
  fun x => (h _).mpr ⟨x, rfl⟩

theorem HasNormKernel.hasFiniteOrder {η : HeckeCharacter F} (h : η.HasNormKernel E) :
    η.HasFiniteOrder :=
  h.isTrivialOnNorm.hasFiniteOrder E

end Langlands.Global.HeckeCharacter
