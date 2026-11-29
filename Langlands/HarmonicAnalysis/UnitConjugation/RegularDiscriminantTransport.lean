import Langlands.HarmonicAnalysis.UnitConjugation.CentralizerScalarExtension
import Langlands.HarmonicAnalysis.UnitConjugation.MatrixAdjointMultiplicity
import Langlands.HarmonicAnalysis.UnitConjugation.RegularScalarExtension

/-! # Transport of the distinguished adjoint coefficient -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open scoped TensorProduct

universe u v w

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- The distinguished adjoint coefficient of a base element maps to the
coefficient of the included element in the scalar extension. -/
theorem adjointEta_baseChange (E : Type w) [Field E] [Algebra F E] (a : A) :
    adjointEta E ((1 : E) ⊗ₜ[F] a) = algebraMap F E (adjointEta F a) := by
  rw [adjointEta, adjointEndomorphism_baseChange E a, LinearMap.charpoly_baseChange,
    Polynomial.coeff_map, (regularScalarExtension F E A).1]
  rfl

/-- Over an infinite field the Lie rank is invariant under algebra equivalence. -/
theorem lieAlgebraRank_algEquiv [Infinite F] {B : Type w} [Ring B] [Algebra F B]
    [FiniteDimensional F B] (e : A ≃ₐ[F] B) : lieAlgebraRank F B = lieAlgebraRank F A := by
  obtain ⟨a, ha⟩ := regularSet_nonempty F (A := A)
  obtain ⟨b, hb⟩ := regularSet_nonempty F (A := B)
  apply le_antisymm
  · rw [← (mem_regularSet_iff F a).mp ha, ← charpoly_adjointEndomorphism_algEquiv e a]
    exact lieAlgebraRank_le F (e a)
  · rw [← (mem_regularSet_iff F b).mp hb, ← charpoly_adjointEndomorphism_algEquiv e.symm b]
    exact lieAlgebraRank_le F (e.symm b)

/-- The distinguished adjoint coefficient is preserved by algebra equivalence. -/
def RegularDiscriminantTransportProperty (F : Type u) [Field F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    (B : Type w) [Ring B] [Algebra F B] [FiniteDimensional F B] : Prop :=
  ∀ (e : A ≃ₐ[F] B) (a : A), adjointEta F (e a) = adjointEta F a

/-- Over an infinite field, the distinguished adjoint coefficient is preserved by every
algebra equivalence of finite-dimensional algebras. -/
def RegularDiscriminantTransportStatement (F : Type u) [Field F] [Infinite F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    (B : Type w) [Ring B] [Algebra F B] [FiniteDimensional F B] : Prop :=
  ∀ (e : A ≃ₐ[F] B) (a : A), adjointEta F (e a) = adjointEta F a

theorem adjointEta_algEquiv [Infinite F] {B : Type w} [Ring B] [Algebra F B]
    [FiniteDimensional F B] : RegularDiscriminantTransportStatement F A B := by
  intro e a
  rw [adjointEta, charpoly_adjointEndomorphism_algEquiv e a, lieAlgebraRank_algEquiv e]
  rfl

end Langlands.HarmonicAnalysis.UnitConjugation
