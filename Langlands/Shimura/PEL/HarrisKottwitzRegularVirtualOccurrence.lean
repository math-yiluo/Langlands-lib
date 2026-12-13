import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.Shimura.PEL.HarrisKottwitzTorusObstruction
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount

/-! # Regular virtual occurrence in the Harris division case -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

section Conditions

local notation "Ω" => AlgebraicClosure E
local notation "Γ" => (Ω ≃ₐ[E] Ω)

/-- The locally liftable part of the auxiliary dual torus modulo scalars
is trivial. In the regular division case this kills every triple character. -/
def TrivialRegularInvariant (γ : D.rationalInvolution.similitudes) : Prop :=
  ∀ (F : IntermediateField E Ω) (e : F ≃ₐ[E] K)
    (S : Type) [Field S] [Algebra F S] [FiniteDimensional F S]
    (u : D.similitudeSubfield γ ≃+* S),
    (∀ a : F, u (algebraMap K (D.similitudeSubfield γ) (e a)) = algebraMap F S a) →
    ∀ (ε : Γ →* Multiplicative (ZMod 2)) (ρ : Γ →* MulAut ((S →ₐ[F] Ω) → ℂˣ)),
    IsLocallyConstant ε → (∀ t, IsLocallyConstant fun s => ρ s t) →
    (∀ s z, ρ s (dualTorusScalar z) = dualTorusScalar (quadraticAction ε s z)) →
    (∀ (s : Ω ≃ₐ[F] Ω) t (i : S →ₐ[F] Ω),
      ρ (s.restrictScalars E) t i = t (s.symm.toAlgHom.comp i)) →
    ∀ t, IsLocallyLiftableDualTorusClass F ρ t → t ∈ Set.range dualTorusScalar

variable (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "emb" => U.embedding.restrictScalars ℚ
local notation "V" => (J ⊗[ℚ] A)

/-- Integers of the coefficient field in its specified embedding. -/
def virtualIntegers : Subring J := (geometricIntegers p).comap (emb).toRingHom

/-- The inclusion in Lemma 18.1, with no prescribed elementary divisors. -/
def HasVirtualLattice (δ : D.rationalInvolution.Points J) : Prop :=
  ∃ Λ : Submodule (virtualIntegers U) V,
    Λ.FG ∧ Submodule.span J (Λ : Set V) = ⊤ ∧ (Λ : Set V) ⊆ virtualPhi U δ '' (Λ : Set V)

/-- The multiplier and the integral cocharacter coinvariant test in ordinary
coordinates. An integral coboundary keeps the conjugate-pair relations. -/
def HasVirtualCocharacter {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (nfun : (K →+* ℂ) → ℕ) (δ : D.rationalInvolution.Points J) : Prop :=
  let ν := (PadicAlgCl.valued p).v
  ν (emb (AlgebraInvolution.Points.multiplier D.rationalInvolution J δ : J)) = ν p ∧
  ∃ (m : ℤ) (d : (K →+* ℂ) → ℤ),
    (∀ i, d i + d (ComplexEmbedding.conjugate i) = n * m) ∧
    ∀ i, ν (pointMatrices B emb δ i).det =
      ν ((p : PadicAlgCl p) ^ ((nfun i : ℤ) + d (frobeniusPerm K p θ i) - d i))

/-- Hypotheses used for the rational reference alone. The auxiliary norm
witness is only a test on slopes and multiplicities. -/
def VirtualReferenceConditions (γ : D.rationalInvolution.similitudes) : Prop :=
  0 < r ∧ IsElliptic D γ ∧ IsRegularRational D γ ∧
  (∃ u : (PrimeLocalIntegers p)ˣ, D.rationalInvolution.multiplier γ = virtualMultiplier r u ∧
    0 < (virtualMultiplier r u : ℚ)) ∧
  ∃ δ : D.rationalInvolution.Points J, HasVirtualLattice (D := D) U δ ∧
    (KottwitzTriple.mk (D := D) (p := p) γ 1 δ).HasMatchingNorm
      (U.frobenius.restrictScalars ℚ) r emb

/-- The regular hypotheses of §18 including §14 condition three. -/
structure VirtualAdmissible (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (t : KottwitzTriple D p J) : Prop where
  unramified : IsUnramifiedAt (rationalPrimePlace p) K
  period : 0 < r
  reflex : localDegree p θ C.hodgeFunction ∣ r
  matching : t.IsEllipticTriple (U.frobenius.restrictScalars ℚ) r emb
  regular : IsRegularRational D t.rational
  multiplier : ∃ u : (PrimeLocalIntegers p)ˣ,
    D.rationalInvolution.multiplier t.rational = virtualMultiplier r u ∧
    0 < (virtualMultiplier r u : ℚ)
  invariant : TrivialRegularInvariant (D := D) t.rational
  lattice : HasVirtualLattice (D := D) U t.delta
  cocharacter : HasVirtualCocharacter U B C.hodgeFunction t.delta

end Conditions

/-- The arithmetic and geometric steps of the correction, with a common
realization functor for the reference and the corrected object. -/
def CanCorrectVirtual {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational) : Prop :=
  ∃ Δ : VirtualDieudonne p (LocalResidueClosure v.1),
    (∃ β, Z.Differences compatibility U t Δ β ∧ β.Unobstructed L) ∧
    (∀ β : VirtualDifferences (D := D) t.rational p, β.Unobstructed L → ∃ b, β.Localizes b) ∧
    ∀ β b, Z.Differences compatibility U t Δ β → β.Localizes b →
      ∃ Y, Z.ChangedBy U t b Y ∧ Y.Realizes compatibility U t hAway Δ

/-- A witness keeps track of the rational entry through the intertwiner as
well as the two given polarized local classes. -/
def VirtualOccurrence (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p))
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (U : FrobeniusExtension.{0} p r) (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  ∃ (Y : VirtualDatum C P v r) (Δ : VirtualDieudonne p (LocalResidueClosure v.1)),
    Y.Realizes compatibility U t hAway Δ ∧
      ∃ (Z : VirtualReference C P v r hAway t.rational) (b : VirtualChange (D := D) t.rational), Z.ChangedBy U t b Y

/-- Existence with prescribed rational type, independently of both final local classes. -/
def HarrisKottwitzRegularVirtualReferenceStatement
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
    (γ : D.rationalInvolution.similitudes) : Prop :=
  D.IsDivision → VirtualReferenceConditions (D := D) U γ →
    Nonempty (VirtualReference C P v r hAway γ)

/-- Local differences, their product, localization and polarized realization. -/
def HarrisKottwitzRegularVirtualCorrectionStatement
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
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  D.IsDivision → VirtualAdmissible U C B t →
    ∀ Z : VirtualReference C P v r hAway t.rational, CanCorrectVirtual compatibility U t Z

/-- Sufficiency in Lemma 18.1 for the regular Harris count. -/
def HarrisKottwitzRegularVirtualOccurrenceStatement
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
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  D.IsDivision → VirtualAdmissible U C B t → VirtualOccurrence C P v hAway compatibility U t

/-- Reduction to rational existence and correction. -/
def HarrisKottwitzRegularVirtualOccurrenceReductionStatement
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
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  HarrisKottwitzRegularVirtualReferenceStatement D C P v hAway U t.rational →
  HarrisKottwitzRegularVirtualCorrectionStatement D C P v hAway U compatibility B t →
  HarrisKottwitzRegularVirtualOccurrenceStatement D C P v hAway U compatibility B t

end Langlands.Shimura.PEL.KottwitzPointCount
