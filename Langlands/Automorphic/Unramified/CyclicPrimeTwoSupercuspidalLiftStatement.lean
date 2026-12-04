import Langlands.Automorphic.Unramified.CyclicTransferStatement
import Langlands.Automorphic.Unramified.NonsplitTwistStablePair
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Cyclic weak base change of a cusp that is supercuspidal at two places

For a Galois extension `E/F` of number fields of prime degree, unramified at the infinite
places, and a Hecke character `η` of `F` whose kernel is the norm image from `E`: a cuspidal
realization `S` over `F` with unitary central character, with supercuspidal components at two
distinct finite places `a` and `b`, has a cuspidal weak base change to `E` with unitary central
character, provided that `a` has two places of `E` above it or that `S` has no supercuspidal
component at `a` isomorphic to its twist by `η_a ∘ det`. This is the existence part of
Arthur–Clozel (1989), Chapter III, Theorem 4.2(a), under these two-place hypotheses. See the
paired Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization

/-- Cyclic weak base change of prime degree for a cusp that is supercuspidal at two places. Let
`E/F` be a Galois extension of number fields of prime degree, unramified at the infinite
places, and let `η` be a Hecke character of `F` with norm kernel `E`. Let `S` be a cuspidal
realization over `F` with unitary central character and with supercuspidal components at two
distinct finite places `a` and `b`. Suppose that `a` has two distinct places of `E` above it,
or that `S` has no supercuspidal component at `a` isomorphic to its twist by `η_a ∘ det`.
Then some cuspidal realization over `E` with unitary central character has a class that is a
weak base change of the class of `S`. -/
def CyclicPrimeTwoSupercuspidalLiftStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    (Module.finrank F E).Prime →
    ∀ η : HeckeCharacter F, η.HasNormKernel E →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization F r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
    ∀ (a b : FinitePlace F), a ≠ b →
      S.isoClass.HasSupercuspidalComponent.{uF, uV} a →
      S.isoClass.HasSupercuspidalComponent.{uF, uV} b →
      ((∃ w₁ w₂ : FinitePlacesAbove E a, w₁ ≠ w₂) ∨
        ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a) →
      ∃ T : CuspidalOperatorRealization E r,
        ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
          IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass

end Langlands.Automorphic.Unramified
