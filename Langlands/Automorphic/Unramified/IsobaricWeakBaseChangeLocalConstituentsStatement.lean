import Langlands.Automorphic.Unramified.IsobaricFiniteLocalConstituents
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.SupercuspidalComponent

/-!
# Local constituent comparison under isobaric weak base change

At a finite place with a single place above it in a cyclic extension, equality
of the local constituent multisets of two unitary isobaric data implies equality
of the corresponding multisets of their weak base changes, when all the
constituents have supercuspidal components at the places under consideration.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality

/-- One step of the local comparison for two unitary isobaric weak base changes
with supercuspidal components at the unique place and the place below it. -/
def IsobaricWeakBaseChangeLocalConstituentsStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (A B : IsobaricData F) (C D : IsobaricData E),
    A.IsUnitary → B.IsUnitary → C.IsUnitary → D.IsUnitary →
    C.IsWeakBaseChangeOf.{uF, uE, uV, uW} A → D.IsWeakBaseChangeOf.{uF, uE, uV, uW} B →
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
      (∀ c ∈ A, c.2.HasSupercuspidalComponent.{uF, uV} v) →
      (∀ c ∈ B, c.2.HasSupercuspidalComponent.{uF, uW} v) →
      (∀ c ∈ C, c.2.HasSupercuspidalComponent.{uE, uV} w.1) →
      (∀ c ∈ D, c.2.HasSupercuspidalComponent.{uE, uW} w.1) →
      A.localConstituentsAt v = B.localConstituentsAt v →
      C.localConstituentsAt w.1 = D.localConstituentsAt w.1

end Langlands.Automorphic.Unramified
