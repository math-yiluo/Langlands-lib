import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleAwayOrbitalComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleCovolume
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

/-! # The common weight of regular count triples -/

noncomputable section

open MeasureTheory NumberField Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j}

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local notation "σ" => D.rationalInvolution
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x
local notation "Gaway" => (σ).PrimeToPoints p
local notation "away" x:max => (localSplit p σ ((σ).finiteAdelicDiagonal x)).2
local notation "Caway" x:max => twistedCentralizer (MonoidHom.id Gaway) (away x)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {a : RegularRationalStableClass D} (M : RegularStableCentralizerMeasures D a p)
  {t : KottwitzTriple D p T.extension.field.Carrier}
  {μaway : Measure (D.rationalInvolution.PrimeToPoints p)}
  {μext : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μext) (ζ : D.rationalInvolution.similitudes)

local notation "χ" x:max => LinearMap.trace ℂ (ℂ ⊗[L] W)
  (D.coefficientRepresentation ρ ((σ).diagonalPoints ℝ x))

/-- In the compact real slice case, the common finite covolume, coefficient
trace and away orbital integral give the count triple's weight once the
relative Hasse multiplicity is fixed. -/
abbrev RegularTripleReferenceWeightStatement : Prop :=
  ∀ [CompactSpace (τ M.reference).realSlice] [μaway.IsMulLeftInvariant],
    D.IsDivision → IsRegularRational D M.reference →
    (σ).IsGeometricallyConjugate M.reference t.rational →
    relativeHasseMultiplicity D t.rational = relativeHasseMultiplicity D M.reference →
    ∀ (Q : FiniteCentralizerQuotient (τ M.reference) M.finite.product)
      (e₀ : RegularCentralizerTransport D M.reference t.rational)
      (e₁ : RegularCentralizerTransport D M.reference ζ),
      M.finite.atP.map (e₀.pointsContinuousEquiv (BaseField p)) = I.finite.atP →
      M.finite.away.map (e₀.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = I.finite.away →
      IsConj t.away (away ζ) →
      let μ := M.finite.away.map ((e₁.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
        (centralizerAwayContinuousEquiv p ζ))
      ∀ [μ.IsMulRightInvariant] [μ.IsHaarMeasure] (ν : Measure (LeftQuotient (Caway ζ))),
        IsCompatible (Caway ζ) μaway μ ν →
        letI := T.extension.localData.topology
        letI := T.extension.localData.valuativeRel
        letI := T.extension.localData.localField
        ∀ h : Gaway → ℂ,
          I.term h (fun x => χ x) =
            ((relativeHasseMultiplicity D M.reference : ℂ) * (Q.covolume : ℂ) *
              orbitalIntegral (away ζ) ν h * χ M.reference) *
            twistedOrbitalIntegral T.twist t.delta (I.atP.quotient ⟨t.delta, Set.mem_singleton _⟩)
              (complexHeckeFunction T.phi)

set_option maxHeartbeats 900000 in
theorem regularTripleReferenceWeight : RegularTripleReferenceWeightStatement ρ M I ζ := by
  intro _ _ hD hγ hstable hmult Q e₀ e₁ hp ha hconj μ _ _ ν hν h
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let : IsSimpleRing A := D.simple
  let := M.realHaar
  let : M.finite.product.IsHaarMeasure := M.finite.haar
  have hQ := sliceCovolumeFactorization (τ M.reference) M.real M.finite.product
    M.rational Q M.rationalCompatible
  have hI := regularTripleCovolume M I Q e₀ hp ha
  have hv : I.finiteQuotient.covolume = Q.covolume := by
    have hpos : M.real Set.univ ≠ 0 :=
      (Measure.measure_univ_pos.mpr (NeZero.ne M.real)).ne'
    have hfin : M.real Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
    have he := (ENNReal.mul_right_inj hpos hfin).mp (hI.symm.trans hQ)
    exact congrArg ENNReal.toReal he
  obtain ⟨k, hk⟩ := isConj_iff.mp hconj
  have haw := regularTripleAwayOrbitalComparison M I hD hγ e₀ e₁ ha k hk ν hν h
  have hreal : KottwitzReal.IsStablyConjugate D ((σ).diagonalPoints ℝ M.reference)
      ((σ).diagonalPoints ℝ t.rational) := by
    change IsConj ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
      ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) _)
    simpa only [pointsMap_diagonalPoints] using
      (IsGeometricallyConjugate.overField (L := ℂ) hstable)
  have ht := KottwitzReal.harrisCoefficientTrace_stable D ρ hreal
  rw [RegularTripleOrbitalData.term, hmult, hv, haw, ← ht]
  ring

end Langlands.Shimura.KottwitzGlobal
