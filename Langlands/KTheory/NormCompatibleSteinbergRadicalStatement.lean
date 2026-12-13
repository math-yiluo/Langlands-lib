import Langlands.KTheory.HilbertNormResidueNormStatement
import Langlands.KTheory.MilnorK2

/-! # The radical of a norm-compatible system of Steinberg symbols -/

namespace Langlands.KTheory

open Langlands.LocalClassField

/-- Over a nonarchimedean local field of characteristic zero containing the `n`th roots
of unity, norm compatibility propagates nondegeneracy modulo `n`th powers to all finite
extensions. The coefficients are kept fixed throughout the tower. -/
def NormCompatibleSteinbergRadicalStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (_ : (primitiveRoots n F).Nonempty)
    (s : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
      SteinbergSymbol E (rootsOfUnity n F)),
    (∀ a : Fˣ, (∀ b, s F a b = 1) → ∃ w : Fˣ, w ^ n = a) →
    (∀ (K E : Type) [Field K] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional F E]
      [FiniteDimensional K E] (a : Eˣ) (b : Kˣ),
      s E a (Units.map (algebraMap K E) b) = s K (normUnits K E a) b) →
    ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] (a : Eˣ),
      (∀ b, s E a b = 1) → ∃ w : Eˣ, w ^ n = a

end Langlands.KTheory
