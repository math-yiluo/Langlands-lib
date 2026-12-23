import Langlands.ClassFieldTheory.Global.FundamentalClassStatement
import Langlands.ClassFieldTheory.Global.ReciprocityStatement

/-! # Restriction of a global fundamental class to complex conjugation -/

namespace Langlands.ClassFieldTheory.Global

open NumberField FundamentalClass
open scoped NumberField

universe u

/-- At a complex place with nontrivial conjugation over the base, the restricted
fundamental class is represented by the single-place sign cocycle. -/
def RealFundamentalClassStatement : Prop :=
  ∀ c : ClassFamily.{u}, Generates c → Restriction c →
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (w : InfinitePlace E) (σ : E ≃ₐ[F] E),
    ComplexEmbedding.IsConj w.embedding σ → σ ≠ 1 →
    ∀ y : RelativeIdeleCocycle F E, y.cohomologyClass = c F E →
      ∃ b : IdeleClassGroup (𝓞 E) E,
        IdeleClassGroup.ofCompletion (𝓞 E) E w (-1) =
          b * relativeIdeleClassAut F E σ b * y (σ, σ)

end Langlands.ClassFieldTheory.Global
