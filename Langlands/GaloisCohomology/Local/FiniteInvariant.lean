import Langlands.GaloisCohomology.Local.Invariant

/-! # Finite relative invariants through a separable closure -/

noncomputable section

namespace Langlands.GaloisCohomology.Local

open ClassFieldTheory.Local

universe u

/-- Inflate the relative class into the separable closure and take the local invariant. -/
def finiteInvariant (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] :
    relativeCohomology F E 2 →+ RationalModIntegers :=
  (invariant F K).toAddMonoidHom.comp
    ((unitsModuleContinuousEquiv F K 2).symm.toAddMonoidHom.comp
      (BrauerComparison.relativeToContinuous F E K 2))

/-- Normalization of a fundamental class by the positive reciprocal degree. -/
def IsFiniteFundamentalClass (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] (a : relativeCohomology F E 2) : Prop :=
  finiteInvariant F E K a = rationalClass (1 / (Module.finrank F E : ℚ))

/-- Relative local invariants identify the finite relative group with the torsion
killed by the degree, and restriction multiplies the invariant by the base degree. -/
def FiniteInvariantStatement : Prop :=
  ∀ (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E],
    Function.Injective (finiteInvariant F E K) ∧
    (∀ q : RationalModIntegers, q ∈ Set.range (finiteInvariant F E K) ↔
      Module.finrank F E • q = 0) ∧
    (∃! a, IsFiniteFundamentalClass F E K a) ∧
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
      [FiniteDimensional F L] [Algebra L E] [Algebra L K]
      [IsScalarTower F L E] [IsScalarTower F L K] [IsScalarTower L E K]
      [IsSepClosure L K] [FiniteDimensional L E] [IsGalois L E],
      Continuous (algebraMap F L) → ∀ a : relativeCohomology F E 2,
        finiteInvariant L E K (relativeRestriction F L E 2 a) =
          Module.finrank F L • finiteInvariant F E K a

end Langlands.GaloisCohomology.Local
