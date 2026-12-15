import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualParityReduction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPDifferencesProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayDifferencesProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeRealizationProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalization
import Langlands.Algebra.LocalDivisionUnramifiedSubfield
import Langlands.Algebra.ReducedCharpolyRegularPowers
/-! # Reduction of regular virtual correction to finite parity -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

section Degree
open Langlands.CentralSimple Langlands.CentralDivision
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)

local notation "T" => D.similitudeSubfieldFixed γ hD
local notation "S" => D.similitudeSubfield γ

private theorem fixed_degree (hreg : IsRegularRational D γ) :
    Module.finrank ℚ T = Module.finrank ℚ E * n := by
  let := D.finite
  let := D.simple
  let := D.central
  let := D.similitudeSubfieldField γ hD
  let : Algebra E S := D.similitudeSubfieldBaseAlgebra γ
  let : IsScalarTower E K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional E S := Module.Finite.trans K S
  have hK : Module.finrank K S = n := by
    let := D.divisionRingOfIsDivision hD
    let x := (D.rationalInvolution.underlyingUnit γ : A)
    have hx : Module.finrank K S = (minpoly K x).natDegree :=
      residueGeneratorSubalgebra_finrank K A x
    rw [hx, minpoly_eq_reducedCharpoly_of_separable x hreg, reducedCharpoly_natDegree,
      reducedDegree, D.dimension, pow_two, Nat.sqrt_eq]
  have he : Module.finrank E T = n := by
    have hh := (Module.finrank_mul_finrank E T S).trans
      (Module.finrank_mul_finrank E K S).symm
    rw [D.similitudeSubfieldFixed_finrank γ hD, hK,
      Algebra.IsQuadraticExtension.finrank_eq_two E K] at hh
    omega
  have tower (H : Type) [Field H] [CharZero H] [Algebra E H] [FiniteDimensional E H] :
      Module.finrank ℚ H = Module.finrank ℚ E * Module.finrank E H :=
    (Module.finrank_mul_finrank ℚ E H).symm
  exact (tower T).trans (congrArg (Module.finrank ℚ E * ·) he)

end Degree

theorem harrisKottwitzRegularVirtualParityReduction
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] [IsCMField K] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (U : FrobeniusExtension.{0} p r)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (t : KottwitzTriple D p U.field.Carrier) :
    HarrisKottwitzRegularVirtualParityReductionStatement D C P v hAway U compatibility B t := by
  intro hD hadm Z
  have heq (β : VirtualDifferences (D := D) t.rational p) :
      β.Unobstructed L ↔ Odd (Module.finrank ℚ E * n) ∨ β.FiniteParity L := by
    rw [VirtualDifferences.unobstructed_iff hD L, fixed_degree hD hadm.regular]
  constructor
  · rintro ⟨Δ, ⟨β, hm, hu⟩, _⟩ he
    exact ⟨Δ, β, hm, ((heq β).mp hu).resolve_left (by simpa using he)⟩
  · intro h
    have hd : ∃ Δ β, Z.Differences compatibility U t Δ β ∧ β.Unobstructed L := by
      rcases Nat.even_or_odd (Module.finrank ℚ E * n) with he | ho
      · obtain ⟨Δ, β, hm, hf⟩ := h he
        exact ⟨Δ, β, hm, (heq β).mpr (.inr hf)⟩
      · obtain ⟨b, hf, hb⟩ := harrisKottwitzVirtualAwayDifferences D C P v hAway compatibility
          t Z hD hadm.regular hadm.matching.2.1
        obtain ⟨Δ, a, ha⟩ := harrisKottwitzVirtualAtPDifferences D C P v hAway U B t hD hadm Z
        exact ⟨Δ, ⟨b, a, hf⟩, ⟨hb, ha⟩, (heq _).mpr (.inl ho)⟩
    obtain ⟨Δ, β, hm, hu⟩ := hd
    exact ⟨Δ, ⟨β, hm, hu⟩, fun β hβ => VirtualDifferences.exists_localizes_of_unobstructed hD β hβ,
      harrisKottwitzVirtualChangeRealization D C P v hAway U compatibility t Z Δ hD hadm.regular⟩

end Langlands.Shimura.PEL.KottwitzPointCount
