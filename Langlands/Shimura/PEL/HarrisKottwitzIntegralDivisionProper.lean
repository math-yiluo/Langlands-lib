import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.Unitary.DivisionCondition
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Properness of the integral Harris moduli schemes in the division case

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§5, printed p. 392. When `End_B(V)` is a division algebra the moduli scheme is proper over
`𝒪_K ⊗ ℤ_(p)`. This file packages the assertion as a proposition about representing schemes
of `WithAwayLevel.classTowerPresheaf`.
See `HarrisKottwitzIntegralDivisionProper.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : ℕ}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p) (P : Prerequisites.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- **Properness in the division case (Kottwitz 1992, §5, p. 392).** If every nonzero element
of `A` is a unit (`D.IsDivision`), then for every sufficiently small tame level `U` the
structure morphism of every representing scheme of the integral moduli functor at `U` is
proper. -/
def IntegralDivisionProperStatement : Prop :=
  D.IsDivision → ∀ U : TameLevel D p, TameLevelSufficientlySmall D p U →
    ∀ R : IntegralRepresentation Dat P hAway compatibility U, IsProper R.structureMap

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
