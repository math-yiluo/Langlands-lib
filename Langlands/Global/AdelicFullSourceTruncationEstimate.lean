import Langlands.Global.AdelicTopSourceTruncationEstimate
import Langlands.Global.AdelicTopCharacteristicPairingLimit
import Langlands.Global.AdelicTopSquareIntegrableChamberDecay
import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof
import Langlands.Global.AdelicSquareIntegrableInducedSiegelGrowth
import Langlands.Global.AdelicSquareIntegrableInducedRelativeWeakTermVanishing
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayAssembly
import Langlands.Global.AdelicRelativeMaximalRemainder
import Langlands.Global.AdelicCharacteristicPairingRootDecay
import Langlands.Global.AdelicProperWeakTermVanishing
import Langlands.Global.AdelicWeakConstantTermAssembly
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof
import Langlands.Global.AdelicSiegelConstantTermGrowth
import Langlands.Global.AdelicSiegelPointTorusFactor
import Langlands.Global.AdelicWeakOrthogonalityRankZero
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof

/-! # The positive-rank full-source truncation estimate

A derived full-source estimate in positive relative rank, corresponding to Delorme's
Theorem 7.1 for the full parabolic `P = G` and a compact in good position, and proved here for
every maximal compact with minimal Iwasawa coverage satisfying the covering conditions. Every
analytic input of `topSourceTruncationEstimate` is discharged: integrability of the
untruncated pairing, vanishing of the proper weak constant terms of the inducing form,
existence of the weak constant terms of the test, and exponentially small comparable
characteristic increments.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors
  Automorphic.GroupSchemeFunctions ImaginaryAxis
open InfiniteAdelicGroupPoints (smoothModel)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)

local notation "A" => AdelicGroupPoints F G
local notation "QG" => NormOneRationalQuotient F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "P" => fam.P fam.top
local notation "pG" => fam.p fam.top
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Z" => fam.positiveSplitComponent fam.top

local instance fullSourceTruncationClosedImmersion : IsClosedImmersion (pG).hom.hom.left :=
  fam.isClosedImmersion_p fam.top

/-- **Derived full-source estimate in positive rank** (corresponding to Delorme 2023,
Theorem 7.1, for `P = G` and a compact in good position). For positive relative rank, a
maximal compact `K` with minimal Iwasawa coverage, compact factors with compact subgroup `K`
and rational covering, and truncation regions covering the norm-one quotient, there is
`c > 0` such that for every family of volumes with full-parabolic value `c⁻¹`, every closed
matrix embedding, every square-integrable form `φ` of the full parabolic and every
logarithmically square-integrable automorphic form `Φ`, the comparison of Theorem 7.1 holds
for the continuation `E` of the Eisenstein series of `φ`. The compact need not be in good
position with respect to the minimal Levi subgroup. -/
def FullSourceTruncationEstimateStatement : Prop :=
    (simpleRelativeRoots fam.i fam.ν).Nonempty → IsMaximalCompactSubgroup F G K →
    C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
    (∀ q : QG, ∃ T, q ∈ fam.truncationRegion hK C T₀ T) →
  ∃ c : ℝ, 0 < c ∧ ∀ (vol : Idx → ℝ), vol fam.top = c⁻¹ →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (φ Φ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc pG (fam.iU fam.top) (fam.l fam.top) φ →
  ∀ (hKP : IsIwasawaCompact pG K) (r : ParabolicRootPresentation pG (fam.l fam.top) (fam.a fam.top))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A fam.top).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F P → A → ℂ),
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n nT nZ : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
    (eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ))
    (eZ : RealCharacterDual F P ≃ₗ[ℝ] (Fin nZ → ℝ)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F P (e x)) →
    ∃ (R : ℝ) (L : ∀ Q : Idx, fam.AffineExponentLabels fam.top Q)
      (expansion : (Fin n → ℝ) → Z → ∀ Q : Idx, fam.UnitaryPairingExpansion Q)
      (omega : V fam.T → Z → (Fin n → ℂ) → ℂ) (DOmega : V fam.T → Z → Set (Fin n → ℂ)),
      let U := {x | ec (imaginarySlice x) ∈ fam.genericParameterRegion fam.top L}
      0 < R ∧ U = Set.univ ∧ IsOpen U ∧ Dense U ∧
      (∀ x ∈ U, ∀ z,
        fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK z
          (E (ec (imaginarySlice x))) Φ (expansion x z) ∧
        ∀ Q, (expansion x z Q).IsLabelledBy (L Q) (ec (imaginarySlice x))) ∧
      (∀ T, fam.IsRegularTruncationParameter R T → ∀ z,
        IsOpen (DOmega T z) ∧ Set.range (imaginarySlice (n := n)) ⊆ DOmega T z ∧
        DifferentiableOn ℂ (omega T z) (DOmega T z) ∧
        ∀ x ∈ U, omega T z (imaginarySlice x) = fam.regularizedPairing vol (expansion x z) T) ∧
      ∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin n → ℝ), Bornology.IsBounded Λ →
        ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
        ∀ T, fam.IsRegularTruncationParameter R T →
        (∀ α ∈ simpleRelativeRoots fam.i fam.ν, δ * ‖eT T‖ ≤ eval fam.T α T) →
        ∀ z, ∀ x ∈ Λ,
          IntegrableOn (fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ)
            (fam.truncationRegion hK C T₀ T) dg ∧
          ‖fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ - omega T z (imaginarySlice x)‖ ≤
            B * Real.exp (-ε * ‖eT T‖) * (1 + ‖eZ (characterLog F P z.val)‖ ^ k)

set_option maxHeartbeats 2400000 in
theorem fullSourceTruncationEstimate : fam.FullSourceTruncationEstimateStatement hK C T₀ := by
  classical
  intro hroot hMax hC hcov hcover
  obtain ⟨c, hc, hEst⟩ := fam.topSourceTruncationEstimate hK C T₀ hroot hMax hC hcov hcover
  refine ⟨c, hc, ?_⟩
  intro vol hVol N d rho hsmooth hcalc hrho φ Φ hΦ hφ hKP r h₁ h₂ h₃ hA hT E hE
    n nT nZ e ec eT eZ hCoord
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst N
      obtain ⟨α, hα⟩ := hroot
      have hbt := congrArg Subtype.val (fam.standardIndex_eq_top_of_rank_zero rho hrho fam.bot)
      have hαb : α ∈ fam.bot.val := by
        rw [hbt]
        exact hα
      exact absurd hαb (Set.notMem_empty α)
    · exact h
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q₁ Q₂ hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
      Q₂ Q₁ hQP f hf
  -- Integrability of the untruncated pairing.
  have hChamber : TopSquareIntegrableChamberDecayStatement := by
    intro F _ _ G _ _ _ fam K hK N d rho hsmooth hcalc hMax hN hrho ψ hψ T₀ j hsetup
    exact squareIntegrableInducedFormAmbientDecay F G fam.connectedReductive K rho hsmooth hcalc
      hMax hrho hN fam hK fam.top ψ hψ T₀ j hsetup
  have hDecay : HasNormOneSiegelRapidDecay rho φ :=
    topSquareIntegrableNormOneDecayReduction hChamber F G fam K hK rho hsmooth hcalc hMax hN hrho
      φ hφ
  have hInt := fam.topCharacteristicPairingIntegrability hK rho hsmooth hcalc hMax hrho φ Φ hφ
    hDecay hΦ
  -- Vanishing of the weak constant terms of the inducing form.
  have hMaximal := squareIntegrableInducedFormRelativeWeakTermVanishing F G fam.connectedReductive
    K rho hsmooth hcalc hMax hrho hN fam hK fam.top φ hφ
  have hWeak : ∀ Q : Idx, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q φ 0 :=
    fam.properWeakTermVanishing rho hsmooth hDec hMax hrho hK φ hφ.1 hMaximal
  -- Existence of the weak constant terms of the test.
  have hTest : ∀ Q : Idx, Q ≠ fam.top → ∃ v, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ v :=
    fun Q _ => logSquareIntegrableWeakConstantTermExistence_of_automorphy hCTAut hDec F G
      fam.connectedReductive K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q
  -- Comparable characteristic increments.
  obtain ⟨Ts, j, hsetup⟩ := exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i
    fam.maximalSplit fam.ν fam.generic
  have hGrowth := squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hMax fam hK
    fam.top φ hφ Ts j hsetup
  have hDerivative (X : smoothModel F d) :
      fam.HasSiegelChamberGrowth j rho (adelicDirectionalValue hsmooth X φ) := by
    simpa only [adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil] using
      hGrowth [X]
  have hRemainder := relativeMaximalRemainderDecay F G fam Kinf rho hsmooth hN hrho fam.top φ hφ.1
    Ts j hsetup hDerivative
  have hForm : fam.HasSiegelChamberGrowth j rho φ := by
    simpa only [adelicIteratedDirectionalValue_nil] using hGrowth []
  have hRoot : fam.HasSiegelSimpleRootDecay j φ := by
    intro α τ Ω hΩ
    exact fam.exists_siegelRootDecay_of_weakTermVanishing j rho hsmooth Kinf hsetup hN hrho fam.top
      ⟨α.val, α.property⟩ hφ.1 hφ.2.1 (hMaximal α.val α.property) hForm
      (hRemainder ⟨α.val, α.property⟩) τ Ω hΩ
  have hΦGrowth : fam.HasSiegelChamberGrowth j rho Φ :=
    fam.hasSiegelChamberGrowth_of_logSquareIntegrable j rho logSquareIntegrableSiegelDerivativeBounds
      hsetup hN hrho hMax hK hΦ
  obtain ⟨hrat, -⟩ := fam.topInducingInvariance (fam.isIwasawaCompact_index hK fam.top) hφ
  have hφc : Continuous φ := (ofRationalSmoothFunction F G φ hrat hφ.1.2.1).val.property
  have hΦc : Continuous Φ := (ofRationalSmoothFunction F G Φ hΦ.1.1 hΦ.1.2.1).val.property
  have hInc := fam.characteristicPairingRootDecay hK C T₀ j rho hC hcov hsetup hrho hN φ Φ hφc hΦc
    (fun g hg x => hrat g hg x) (fun g hg x => hΦ.1.1 g hg x) hRoot hΦGrowth hInt eT
  exact hEst vol hVol rho hsmooth hcalc hrho φ Φ hΦ hφ hInt hWeak hTest hKP r h₁ h₂ h₃ hA hT E hE
    e ec eT eZ hCoord hInc

end Langlands.Global.StandardParabolicFamily
