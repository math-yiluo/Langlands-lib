import Langlands.KTheory.HilbertNormResidue
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Norm compatibility of the arithmetic Hilbert symbol

The statement `HilbertNormResidueNormStatement` is the identity
`(a, b)_{K'} = (N_{K'/K} a, b)_K` for the arithmetic symbol
`hilbertNormResidue`, the entry-exchanged form of the formula asked for in
Serre, *Local Fields* (1979), Chapter XIV, §2, Exercise 4
(`serre-1979-local-fields`).
-/

namespace Langlands.KTheory

open Langlands.LocalClassField

universe u v

/-- For a finite separable extension `K'` of a nonarchimedean local field `K`
whose valuation extends that of `K`, both containing a primitive `n`-th root
of unity, the arithmetic Hilbert symbol over `K'` of a unit `a` of `K'` and
a unit `b` of `K` is the image of the symbol over `K` of the norm of `a`
and `b`. -/
def HilbertNormResidueNormStatement : Prop :=
  ∀ (K : Type u) (K' : Type v) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] [Algebra K K'] [FiniteDimensional K K']
    [Algebra.IsSeparable K K']
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (hζ' : (primitiveRoots n K').Nonempty) (a : K'ˣ) (b : Kˣ),
    ((hilbertNormResidue hζ' a (Units.map (algebraMap K K').toMonoidHom b) : K'ˣ) : K') =
      algebraMap K K' ((hilbertNormResidue hζ (normUnits K K' a) b : Kˣ) : K)

end Langlands.KTheory
