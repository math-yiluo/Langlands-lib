import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMWeil

/-! # A rational away comparison with the CM period data -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped NumberField
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1

namespace VirtualReference
variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
variable (hD : D.IsDivision)
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit t.rational : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : S)

private theorem away_nontrivial (p : ℕ) [Fact p.Prime] : Nontrivial (PrimeToFiniteAdeles p) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (p + 1)
  let : Fact q.Prime := ⟨hp⟩
  let w : PrimeToFinitePlace p := ⟨rationalPrimePlace q, by
    intro hx
    have he := eq_rationalPrimePlace p hx
    exact (Nat.ne_of_gt hq) (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective he))⟩
  exact (RestrictedProduct.evalRingHom (fun v : PrimeToFinitePlace p => FiniteCompletion ℚ v.1) w).domain_nontrivial

/-- A choice of the image of the diagonal idempotent. -/
def diagonalImage : RationalIdempotentImage (Z.diagonalEnd hD) :=
  Classical.choice (RationalIdempotentImage.nonempty _ (Z.diagonalEnd_idempotent hD))

/-- Obtain a rational change of the away polarization and retain both comparison
identities on the CM lift for the same change. -/
theorem exists_cmPeriodData (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (θ : ℂ ≃+* PadicAlgCl p) (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U t.rational) (u : ComplexExponentialSystem)
    (a : Aˣ) (ha₀ : VirtualForms.diagonalFunctional D t.rational C a.val ≠ 0) :
  letI := D.finite
  letI := D.similitudeSubfieldField t.rational hD
  letI := D.similitudeSubfieldBaseAlgebra t.rational
  letI : NumberField (S) := NumberField.of_module_finite K _
  letI := virtualFieldCM D C hD t.rational ha.2.1
  ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
    (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S)),
  let J := T.geometricPolarization κ P
  ∃ (b : VirtualChange (D := D) t.rational) (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) (c : S),
      Nonempty (RationalAwayFrame t Z compatibility b) ∧ c ≠ 0 ∧
      J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c).asHom
          (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) ∧
      ∀ x : S, InitialPolarization.averageForm (u.normalizedRegularForm T.complexAction f Ω)
        H 1 (c * (x * b.val.val)) = VirtualForms.diagonalFunctional D t.rational C a.val x := by
  have some_x : ∃ x, VirtualForms.diagonalFunctional D t.rational C a.val x ≠ 0 := by
    by_contra! hzero
    exact ha₀ (LinearMap.ext hzero)
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  let := away_nontrivial p
  intro T _ e H J
  obtain ⟨f, Ω, c, Q, hc, hQ⟩ := exists_cmWeilFrame t Z compatibility hD I θ ha.2.1 u a.val T e H
  obtain ⟨b, hb, hrow⟩ := DiagonalWeilFrame.exists_rationalAwayFrame t Z compatibility hD
    ha.2.2.1 I a.val ha₀ Q
  obtain ⟨x, hx⟩ := some_x
  have hn : c ≠ 0 := by
    intro hz
    apply hx
    rw [← hrow, hQ, hz, zero_mul, map_zero]
  refine ⟨b, f, Ω, c, hb, hn, hc, ?_⟩
  intro y
  exact (hQ (y * b.val.val)).symm.trans (hrow y)

include hD in
/-- The rational away frame exists for every supplied reference satisfying the
regular virtual hypotheses, with any choice of complex comparison. -/
theorem exists_rationalAwayFrame (θ : ℂ ≃+* PadicAlgCl p) (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U t.rational) :
    ∃ b : VirtualChange (D := D) t.rational, Nonempty (RationalAwayFrame t Z compatibility b) := by
  obtain ⟨a, ha₀⟩ := VirtualForms.exists_diagonalFunctional D t.rational C hD
  obtain ⟨u⟩ := complexExponentialStatement
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  let I := diagonalImage t Z hD
  obtain ⟨I'⟩ := Z.nonempty_cmLift hD I θ U ha
  obtain ⟨T, d, e⟩ := I'
  let := d
  obtain ⟨H⟩ := CMTraceBasis.nonempty (S)
  obtain ⟨b, _, _, _, hb, _⟩ := exists_cmPeriodData t Z compatibility hD I θ U ha u a ha₀ T e H
  exact ⟨b, hb⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
