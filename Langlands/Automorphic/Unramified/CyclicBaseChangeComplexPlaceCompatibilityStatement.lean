import Langlands.Automorphic.Unramified.CyclicTransferStatement
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.Unramified.ComplexPlaceParameterTransport
import Langlands.Automorphic.IsobaricComplexPlaceParameter
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Cyclic weak base change over a CM field at complex places

Statement only (no proof). For a cyclic Galois extension `E/F` of a CM field, of any degree,
a cuspidal realization over `F` with unitary central character and a unitary isobaric weak
base change of it over `E` have corresponding parameters at the complex places. See the
paired Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.LocalFactor.Archimedean

/-- **Complex-place compatibility of cyclic weak base change over a CM field.** Let `F` be a
CM field and `E/F` a cyclic Galois extension. Let `S` be a cuspidal realization of rank
`r + 1` over `F` with unitary central character, and `D` unitary isobaric data over `E` that
is a weak base change of the singleton of the class of `S`. Then for every complex place `v`
of `F`, every place `w` of `E` above `v` and every list `ds` of complex character data, the
singleton of the class of `S` has the parameter `ds` at `v` if and only if `D` has the
parameter `complexPlaceParameterTransport v w ds` at `w`. -/
def CyclicBaseChangeComplexPlaceCompatibilityStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F]
    [NumberField.IsCMField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [IsCyclic (E ≃ₐ[F] E)]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (S : CuspidalOperatorRealization F r) (D : IsobaricData E),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      D.IsUnitary →
      IsobaricData.IsWeakBaseChangeOf.{uF,uE,uV,uW} D
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)) →
      ∀ (v : {v : NumberField.InfinitePlace F // v.IsComplex})
        (w : InfinitePlacesAbove E v.1) (ds : List ComplexCharacterData),
        IsobaricData.HasComplexPlaceParameter
            (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass))
            v ds ↔
          D.HasComplexPlaceParameter (complexPlaceAbove v w)
            (complexPlaceParameterTransport v w ds)

end Langlands.Automorphic.Unramified
