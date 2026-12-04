import Langlands.Correspondence.Laumon.LocalFourierInverse

/-!
# Local invariants of the reflected Tate twist `W ↦ a^* W(1)`

Statement that the correction `W ↦ a^* W(1)` of an end trait (`localFourierReflectionTateFunctor`)
is fully faithful and keeps the rank of the monodromy and the dimension of every slope summand
of its restriction to the Galois group of the completion, hence the slopes and the Swan
conductor (Laumon 1987, (2.1.2.4)–(2.1.2.5), p. 152, used in (2.4.3) and (2.5.6)).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- **The reflected Tate twist keeps the local invariants.** For a finite field `k`, a prime
`ℓ ≠ char k` and an end `e`, the functor `W ↦ a^* W(1)` on arithmetic lisse sheaves on the
punctured end is full and faithful, and for every `W` the monodromy of `a^* W(1)` has the rank of
the monodromy of `W`, and after restriction along `completionRestriction k` the slope-`μ`
summands of both have the same dimension for every `μ`. -/
def LocalFourierReflectionTateInvarianceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (e : FourierEnd),
    (localFourierReflectionTateFunctor (k := k) ℓ e).Full ∧
      (localFourierReflectionTateFunctor (k := k) ℓ e).Faithful ∧
      ∀ W : LocalFourierEndLisse k ℓ e,
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
            ((localFourierReflectionTateFunctor ℓ e).obj W)).rank =
          (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).rank ∧
        ∀ μ : ℝ,
          Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
            ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
              ((localFourierReflectionTateFunctor ℓ e).obj W)).restrict
                (completionRestriction k)) μ) =
          Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
            ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) W).restrict
              (completionRestriction k)) μ)

end Langlands.Henniart.Laumon
