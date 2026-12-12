import Langlands.BaseChange.Unitary.CompletedBaseField
import Langlands.Global.AdelicFunctoriality.Extension
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.RingTheory.Frobenius

/-! # Arithmetic Frobenius in the unramified completion of a number field -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension NumberField

universe u v

namespace Langlands.BaseChange.Unitary

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

local instance completionFrobeniusCharZero (K : Type u) [Field K] [NumberField K] (p : FinitePlace K) :
    CharZero (FiniteCompletion K p) :=
  charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K p)).injective

/-- At an unramified prime of a finite Galois extension of number fields, the
completed field embeds as the fixed field of the appropriate power of arithmetic
Frobenius. The local automorphism intertwines the global arithmetic Frobenius
at the chosen prime, and the embedding restricts to the canonical map of the
base completion. -/
def UnramifiedCompletionFrobeniusEmbeddingStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (p : FinitePlace K) (q : FinitePlacesAbove L p),
    Algebra.IsUnramifiedAt (𝓞 K) q.val.asIdeal →
    let F := FiniteCompletion K p
    let B := FiniteCompletion L q.val
    ∃ (c : B ≃ₐ[F] B)
      (T : FrobeniusFieldEmbedding F B (Module.finrank F B) c.toRingEquiv),
      orderOf c = Module.finrank F B ∧
      (∀ a : F, T.fieldMap (algebraMap F B a) = completedBaseFieldMap F a) ∧
      ∀ x : L, c (algebraMap L B x) =
        algebraMap L B (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) q.val.asIdeal x)

end Langlands.BaseChange.Unitary
