import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.Unramified.ComplexPlaceParameterTransport
import Langlands.Automorphic.IsobaricComplexPlaceParameter
import Mathlib.FieldTheory.Galois.Basic

/-!
# Complex-place parameters of an isobaric weak base change above one place

Statement only (no proof). Let `E/F` be a Galois extension of number fields and `DE` isobaric
data over `E` that is a weak base change of isobaric data over `F`. If `DE` has the aggregate
parameter `ds` at a place `w` of `E` above a complex place `v` of `F`, and `ds'` at another place
`w'` above `v`, then `ds` and `ds'`, both read in the selected coordinates at `v`, agree up to
order. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.LocalFactor.Archimedean

/-- **Galois stability of the complex-place parameters of a weak base change.** Let `E/F` be a
Galois extension of number fields and `DE` isobaric data over `E` that is a weak base change of
isobaric data `DF` over `F`. Let `v` be a complex place of `F` and `w`, `w'` places of `E` above
`v`. If `DE` has the aggregate parameter `ds` at `w` and `ds'` at `w'`, then the lists obtained
by reading `ds` and `ds'` in the selected coordinates at `v`
(`complexPlaceParameterTransport`) are permutations of each other. -/
def IsobaricWeakBaseChangeComplexParameterStabilityStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] (DE : IsobaricData E) (DF : IsobaricData F),
    IsobaricData.IsWeakBaseChangeOf.{uF,uE,uV,uW} DE DF →
    ∀ (v : {v : NumberField.InfinitePlace F // v.IsComplex})
      (w w' : InfinitePlacesAbove E v.1) (ds ds' : List ComplexCharacterData),
      DE.HasComplexPlaceParameter (complexPlaceAbove v w) ds →
      DE.HasComplexPlaceParameter (complexPlaceAbove v w') ds' →
      (complexPlaceParameterTransport v w ds).Perm (complexPlaceParameterTransport v w' ds')

end Langlands.Automorphic.Unramified
