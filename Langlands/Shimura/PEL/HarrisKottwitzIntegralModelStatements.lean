import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.HarrisKottwitzIntegralDivisionProper
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction

/-! # Existence and good reduction of the integral Harris moduli schemes

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §§5–6, printed pp. 389–393, gives the prime-local PEL problem, its
representability and the level maps. The assertion at almost all primes uses the
finite-presentation limits of EGA IV 8.8.2, 8.10.5 and 17.7.8. See the paired page
for the localized-order condition and its relation to the rational level.
-/

noncomputable section

open AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers
open Langlands.Shimura.CompactOpenLevel (inverseOpposite)
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel (SmallCMLevel)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ}

section Existence

variable {j : L →+* K}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p) (P : Prerequisites.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- At every sufficiently small tame level the integral moduli functor has a representing
scheme, and every representing scheme is separated and of finite type over the prime-local
base. This is the existence and finiteness part of `IntegralRepresentabilityStatement`. -/
def IntegralRepresentabilityExistenceStatement : Prop :=
  ∀ U : TameLevel D p, TameLevelSufficientlySmall D p U →
    Nonempty (IntegralRepresentation Dat P hAway compatibility U) ∧
      ∀ R : IntegralRepresentation Dat P hAway compatibility U,
        IsSeparated R.structureMap ∧ LocallyOfFiniteType R.structureMap ∧
          QuasiCompact R.structureMap

end Existence

variable (D) [Algebra L K]
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (P : Prerequisites.{0}) (h : Global.RationalProfiniteIntegerAdeleComparison)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- For each small rational level, outside a finite set of rational primes, a datum whose
order localizes the fixed global Harris order and whose hyperspecial level is the local
factor of that rational level has smooth representing schemes and finite étale tame level
maps. In the division case its representing schemes are proper. -/
def IntegralModelAlmostAllPrimesStatement : Prop :=
  letI := D.finite
  letI : Module.Finite ℚ A := Module.Finite.trans K A
  ∀ U₀ : SmallCMLevel D, ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
    ∀ (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
      (Dat : HarrisKottwitzPrimeLocalDatum D C p) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p))
      (_hsplit : (inverseOpposite U₀.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (Kp.level.subgroup.comap (D.rationalInvolution.dividingLocalMap p
          ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
      (_hOrder : Dat.order.toSubmodule = Submodule.span (PrimeLocalIntegers p)
        (D.harrisHodgePELIntegralOrder C : Set A)),
      IntegralRepresentabilityStatement Dat P hAway compatibility ∧
        IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility ∧
          IntegralDivisionProperStatement Dat P hAway compatibility

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
