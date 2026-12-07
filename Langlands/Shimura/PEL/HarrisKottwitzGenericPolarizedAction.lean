import Langlands.Shimura.PEL.HarrisKottwitzGenericDeterminant
import Langlands.Shimura.PEL.HarrisIntegralCMFaithfulAction

/-! # Rational polarized actions of prime-local Harris tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField _root_.Algebra
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {S : Scheme.{0}} {P : Prerequisites.{0}} {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P b)

local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "DB" => (W).dual P
local notation "ρ" => X.rationalAction
local notation "λ₀" => homPToHom0 p B DB X.polarization
local notation "α" => CategoryTheory.End.linearEquiv.toLinearMap.comp (ρ).toLinearMap
local notation "dual₀" => dualHom0 P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).hasDual ((W).additivity P W)
  (W).inverseBundle (W).evaluation (W).inverseBundle (W).evaluation (W).geometry (W).geometry
local notation "Compatible" => IsInvolutionCompatible P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual ((W).additivity P W)
  (W).inverseBundle (W).evaluation (W).geometry

omit [IsCMField K] in
/-- Localized Rosati compatibility extends over the rational order basis. -/
theorem rationalAction_involutionCompatible :
    letI := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
    Compatible (ρ).toRingHom λ₀ := by
  let _ := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
  let adjoint := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution.linear
  let lhs : A →ₗ[ℚ] Hom0 B DB := ((comp0 B B DB).flip λ₀).comp α
  let rhs : A →ₗ[ℚ] Hom0 B DB := ((comp0 B DB DB) λ₀).comp ((dual₀).comp ((α).comp adjoint))
  have heq : lhs = rhs := by
    apply Dat.ratBasis.ext
    intro k
    rw [Dat.ratBasis_apply]
    let x := Dat.basis k
    change comp0 B B DB (ρ (x : A)).asHom λ₀ =
      comp0 B DB DB λ₀ (dual₀ (ρ (Dat.orderInvolution x : A)).asHom)
    rw [X.rationalAction_order x, X.rationalAction_order (Dat.orderInvolution x)]
    have h := congrArg (homPToHom0 p B DB) (X.rosati (Dat.orderInvolution x))
    have hinv : Dat.orderInvolution (Dat.orderInvolution x) = x :=
      Subtype.ext ((D.harrisHodgePELAlgebra C).involution.involutive (x : A))
    rw [hinv, homPToHom0_compP, homPToHom0_compP, DualWitness.homPToHom0_dualP] at h
    exact h
  intro x
  exact DFunLike.congr_fun heq x

/-- A positive, prime-to-`p` denominator and its actual polarization numerator. -/
structure PolarizationNumerator where
  denominator : ℕ
  numerator : B ⟶ DB
  coprime : denominator.Coprime p
  isPolarization : (W).IsPolarization P numerator
  isPrimeToPIsogeny : IsPrimeToPIsogeny p numerator
  numerator_eq : (denominator : PrimeLocalIntegers p) • X.polarization = homToHomP p numerator

/-- Choose an actual prime-to-`p` polarization representing the localized one. -/
def polarizationNumerator : PolarizationNumerator X :=
  Classical.choice (by
    obtain ⟨_, N, μ, hN, hμ, hdeg, heq⟩ := X.isPolarization
    exact ⟨⟨N, μ, hN, hμ, hdeg, heq⟩⟩)

variable {X}

omit [IsCMField K] in
theorem PolarizationNumerator.rational_eq (u : PolarizationNumerator X) :
    Langlands.Rationalization.ofHom u.numerator = (u.denominator : ℚ) • λ₀ := by
  have h := congrArg (homPToHom0 p B DB) u.numerator_eq
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h
  exact h.symm

omit [IsCMField K] in
/-- A denominator prime to the prime `p` is positive. -/
theorem PolarizationNumerator.denominator_pos (u : PolarizationNumerator X) :
    0 < u.denominator := by
  refine Nat.pos_of_ne_zero fun hz => (Fact.out : p.Prime).ne_one ?_
  simpa only [hz, Nat.coprime_zero_left] using u.coprime

variable (X) (s : S ⟶ Spec (.of K)) (hS : Nonempty S)

/-- On a nonempty generic base, the rationalized tuple and a genuine polarization numerator
form an actual faithful polarized action. -/
def toGenericPolarizedAction (u : PolarizationNumerator X) :
    letI := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
    PolarizedWeilLevel.PolarizedAction P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality S A := by
  letI := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
  letI : IsSimpleRing A := D.simple
  have hn : 0 < n := lt_trans Nat.zero_lt_one D.rank_gt_one
  have hg : 0 < Module.finrank ℚ E * n ^ 2 := mul_pos Module.finrank_pos (pow_pos hn 2)
  letI : Nontrivial (End0 B) := rationalEnd_nontrivial_of_relativeDimension B hS
    (HarrisTaylorCMWeilLevel.cmBaseTorsionUnit s) _ hg X.dimension
  refine
    { actionObj := RationalAlgebraAction.of B ρ
      hasDual := (W).hasDual
      geometry := (W).geometry
      inversePoincare := (W).inverseBundle
      evaluation := (W).evaluation
      dualEndAdditivity := (W).additivity P W
      polarization := u.numerator
      isPolarization := u.isPolarization
      faithful := RingHom.injective (ρ).toRingHom
      involutionCompatible := ?_ }
  change Compatible (ρ).toRingHom (Langlands.Rationalization.ofHom u.numerator)
  refine (congrArg (fun l : Hom0 B DB => Compatible (ρ).toRingHom l) u.rational_eq).mpr ?_
  exact IsInvolutionCompatible.smul P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W).hasDual ((W).additivity P W)
    (W).inverseBundle (W).evaluation (W).geometry X.rationalAction_involutionCompatible _

/-- On the generic restriction the polarized action satisfies the rational Harris determinant
at the CM-conjugate structure map. -/
theorem toGenericPolarizedAction_condition (hb : b = s ≫ primeLocalGenericMap K p)
    (u : PolarizationNumerator X) :
    HarrisPolarizedWeilLevel.PositiveObjectCondition D C
      (isCMSection_harrisCMSection E (algebraMap L K) τ₀) P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      (D.harrisTaylorReflexStructure C (s ≫ cmConjugationBaseMap E K))
      (X.toGenericPolarizedAction s hS u) := by
  apply (genericDeterminantCondition_iff Dat s B X.action ρ X.rationalAction_order).mp
  rw [← hb]
  exact X.determinant

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
