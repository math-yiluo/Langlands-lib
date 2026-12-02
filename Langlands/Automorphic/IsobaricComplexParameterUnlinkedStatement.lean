import Langlands.Automorphic.IsobaricComplexPlaceParameter
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit

/-!
# Unitary isobaric data have unlinked complex-place parameters

Statement only (no proof). If every cuspidal constituent of isobaric data `D` over a number field
is unitarizable, then no two characters of an aggregate parameter of `D` at a complex place are
linked in the sense of `Langlands.Archimedean.IsComplexLinked`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF

namespace Langlands.Automorphic

open Langlands.Global Langlands.LocalFactor.Archimedean

/-- **Unlinkedness of the complex-place parameter of unitary isobaric data.** Let `F` be a
number field and `D` isobaric data over `F` all of whose cuspidal constituents are unitarizable.
If `D` has the aggregate parameter `ds` at a complex place `v` of `F`, then no two characters
of `ds` are linked: `ds` satisfies `Langlands.Archimedean.IsComplexUnlinked`. -/
def IsobaricComplexParameterUnlinkedStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (D : IsobaricData F) (v : {v : NumberField.InfinitePlace F // v.IsComplex})
    (ds : List ComplexCharacterData),
    D.IsUnitary → D.HasComplexPlaceParameter v ds → Langlands.Archimedean.IsComplexUnlinked ds

end Langlands.Automorphic
