import Langlands.Shimura.Unitary.HarrisClozelUnitaryParameter
import Langlands.Shimura.Unitary.UnitaryBaseChangeSatakeAlgebra
import Langlands.Shimura.LevelHeckeScalarExtension

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified SatakeAlgebra LevelHecke CentralSimpleUnitaryData

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {n p : ℕ} [Fact p.Prime]
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

local notation "L" => linearLevel K n p
local notation "J" => unitaryLevel c
local notation "Λ₀" => unitaryCocharacters E K (rationalPrimePlace p) n
local notation "ν" => unitaryChartValuation c hp

/-- The normalized Satake identity also identifies the unweighted rational sums
on cocharacters because the same nonzero weight occurs on each norm fibre. -/
theorem unitaryBaseChange_mapDomain (B : UnitarySphericalBaseChange c) (φ : LevelHeckeAlgebra ℚ L) :
    (heckeFun (B.hom φ)).mapDomain (ν).coset =
      (heckeFun φ).mapDomain (normExponentHom E ∘ linearChartValuation.coset) := by
  have hu : B.unitaryIwasawa = unitaryIwasawaExponents c hp := by
    have ext (a b : UnitaryIwasawaExponents c) : a = b := by
      have he : a.exponent = b.exponent := funext fun q => (a.exponent_spec q _).mpr
        ((b.exponent_spec q _).mp rfl)
      cases a; cases b; congr
    exact ext _ _
  have hl : B.linearIwasawa = linearIwasawaExponents hp := by
    have ext (a b : LinearIwasawaExponents K n p) : a = b := by
      have he : a.exponent = b.exponent := funext fun q => (a.exponent_spec q _).mpr
        ((b.exponent_spec q _).mp rfl)
      cases a; cases b; congr
    exact ext _ _
  have h := B.satake_eq φ
  rw [hu, hl] at h
  apply Finsupp.mapDomain_injective unitaryExponentHom_injective
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  ext a
  let w := fun b : Exponents K n p => (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing b)
  have hw : w a ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (primeSqrt_pos (p := p))).ne')
  apply Rat.cast_injective (α := ℂ)
  apply mul_right_cancel₀ hw
  refine Eq.trans ?_ ((congrArg (fun z => z a) h).trans (mapDomain_linearSatake_apply hp φ a))
  exact (KottwitzLocal.grouped_coefficients_apply (heckeFun (B.hom φ))
    (unitaryExponentHom ∘ (ν).coset) w a).symm

/-- The unnormalized character on the linear lattice obtained by composing with norm. -/
def unitaryNormCharacter (ξ : unitaryTorus c →* ℂˣ) : Multiplicative (Exponents K n p) →* ℂˣ :=
  (ξ.comp (unitaryCocharHom c)).comp (normExponentHom E).toMultiplicative

/-- The Hecke scalar of the base change is the linear Iwasawa coset sum against
the unnormalized norm character. -/
theorem unitarySatakeCharacter_baseChange (B : UnitarySphericalBaseChange c)
    (ξ : unitaryTorus c →* ℂˣ) (φ : LevelHeckeAlgebra ℚ L) :
    unitarySatakeCharacter c hp ξ (changeCoefficientRing J (algebraMap ℚ ℂ) (B.hom φ)) =
      (heckeFun φ).sum fun q x => (x : ℂ) *
        (unitaryNormCharacter c ξ (Multiplicative.ofAdd (linearChartValuation.coset q)) : ℂ) := by
  let f (m : Λ₀) := (ξ (unitaryCocharHom c (Multiplicative.ofAdd m)) : ℂ)
  have h := congrArg (fun z : Λ₀ →₀ ℚ => z.sum fun m x => (x : ℂ) * f m)
    (unitaryBaseChange_mapDomain c hp B φ)
  rw [KottwitzLocal.sum_weighted_mapDomain, KottwitzLocal.sum_weighted_mapDomain] at h
  refine Eq.trans ?_ h
  rw [unitarySatakeCharacter_apply]
  change ((heckeFun (B.hom φ)).mapRange (algebraMap ℚ ℂ) (map_zero _)).sum _ = _
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [unitaryCocharacterEvaluation_single, one_mul, IwasawaValuation.coset_out]
  rfl

/-- The same formula on the fixed vectors of a subquotient of the principal series. -/
theorem unitaryBaseChange_act (B : UnitarySphericalBaseChange c)
    (ξ : unitaryTorus c →* ℂˣ) (hξ : IsUnitaryUnramifiedCharacter c ξ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (UnitaryPoints p D) V}
    (hτ : IsSubquotientOf (unitaryPrincipalSeries c ξ).representation τ)
    (φ : LevelHeckeAlgebra ℚ L) (v : fixedVectors τ J) (hunr : IsUnramifiedAt (rationalPrimePlace p) K) :
    (changeCoefficientRing J (algebraMap ℚ ℂ) (B.hom φ)) • v =
      ((heckeFun φ).sum fun q x => (x : ℂ) *
        (unitaryNormCharacter c ξ (Multiplicative.ofAdd (linearChartValuation.coset q)) : ℂ)) • v := by
  rw [unitarySatakeCharacter_act_subquotient c hunr ξ hξ hτ, unitarySatakeCharacter_baseChange]

end Langlands.Shimura.UnitaryFundamentalLemma
