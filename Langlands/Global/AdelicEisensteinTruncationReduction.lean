import Langlands.Global.AdelicEisensteinComparableIncrements
import Langlands.Global.AdelicEisensteinCentralContinuity
import Langlands.Global.AdelicEisensteinLabelledPairingData
import Langlands.Global.AdelicTestedTruncationLimitOfPackets
import Langlands.Global.AdelicTruncationAnalyticAssembly
import Langlands.Global.AdelicLowerInductionEstimate
import Langlands.Global.AdelicWeakOrthogonalityRankZero
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicSiegelCompactTruncationInduction

/-! # Reduction of the Eisenstein truncation estimate to its analytic inputs

By the induction on the rank of `Langlands.Global.AdelicSiegelCompactTruncationInduction`,
`EisensteinTemperedTruncationEstimateStatement` (Delorme 2023, Theorem 7.1) follows from its
inductive step `SiegelCompactTruncationInductionStepStatement`, the comparison for the proper
standard sources `P ≠ G`. This module proves that inductive step from three Library statements,
Delorme's (4.3) (`EisensteinWeakBruhatConstantTermStatement`), the continuation of Eisenstein
series near the imaginary axis (`EisensteinImaginaryContinuationStatement`) and Delorme's (4.6)
on the norm-one quotient (`ProperEisensteinNormOneOrthogonalityStatement`), together with
`EisensteinTruncationSourceHypothesesStatement`. The latter collects, for every proper source,
four analytic inputs of Delorme's proof: the orthogonality of the sliced remainders of the weak
constant terms, pointwise bounds on the proper shells in the form of (7.17) and (7.18), the weak
remainder data of the minimal shell, and the vanishing of the wave-packet pairing on a dense open
set of imaginary parameters (the consequence of Lemma 7.4 used in Lemma 7.5). The proof combines
`eisensteinLabelledPairingData`, `eisensteinCentralContinuity`, `eisensteinComparableIncrements`,
`testedTruncationLimitOfWavePackets` and `truncationAnalyticAssembly`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  ImaginaryAxis Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

private local instance eisRedAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance eisRedAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance eisRedFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Fun" => (AdelicGroupPoints F G → ℂ)
local notation "low[" J "]" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "KM[" J "]" => K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "rhoM[" J "]" => rho.restrict (fam.l J ≫ fam.p J)
local notation "hsM[" J "]" => fam.leviSmooth J
local notation "hcM[" J "]" => adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)
local notation "QG" => NormOneRationalQuotient F G
local notation "QHaar" => normOneRationalQuotientHaarMeasure F G
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

/-- **Analytic inputs for one Eisenstein source** (from the proof of Delorme 2023, Theorem 7.1,
journal pp. 26–32). Write `E x` for `E (ec (imaginarySlice x))` and `q̇` for the chosen
representative `Quotient.out q` in `G(𝔸)¹` of a class `q` of the norm-one quotient. The four
conjuncts are:

* (e) for every family `hKM` of Iwasawa coverages of the inverse images `KM J` of `K` in the
  standard Levi factors, every proper nonempty standard index `J`, every `x`, every `I ≤ J`,
  every weak constant term `EI` of `E x` along `I` and every square-integrable finite-twist
  decomposition `(s, φI)` of `EI`, the normalized relative Levi slice at every `y` and `k` of the
  remainder `EI - ∑ λ ∈ s, parameterTwist (φI λ) λ` satisfies `IsSquareIntegrableOrthogonal`
  for `KM J` along the index of `I` in the intrinsic family of `M_J`;
* (g) there is `Rg` such that for every `δ > 0`, every bounded `B₀` and every proper nonempty
  `J` there are `Mb > 0`, `εb > 0` and `p` such that, at the shell points `g` of `J` between
  cutoffs `eT.symm t` and `eT.symm t + eT.symm s` with `t`, `s` in the sector of margin `δ`,
  `eT.symm t` regular above `Rg` and `‖s‖ ≤ ‖t‖`, for `x ∈ B₀` and weak constant terms `χ` of
  `E x` and `χΦ` of `Φ` along `J`: `|E x g|` and `|Φ g|` are at most `w(g) Mb (1 + ‖t‖)^p`, and
  `|E x g - χ g|` and `|Φ g - χΦ g|` are at most `w(g) Mb e^{-εb ‖t‖}`, where `w(g)` is the norm
  of the minimal shell half-modulus;
* (m) for all pairing data `e₀` with `IsWeakConstantTermPairingExpansion` for `(E x, Φ)` at the
  unit central translate and every `x`, there is `Rm` such that for every `δ > 0` and every
  bounded `B₀` the functions `q ↦ E x q̇` and `q ↦ Φ q̇` have weak remainder data on the minimal
  shell (`HasWeakShellRemainderData` for `fam.bot`) with threshold `Rm`;
* (a) there is an open dense `U₀ ⊆ ℝⁿ` such that for every smooth compactly supported real `β`
  with topological support in `U₀` the wave-packet pairing
  `y ↦ (∫ x, β x * E x ẏ) * conj (Φ ẏ)` is integrable on the norm-one quotient for its Haar
  measure, with integral zero. -/
def EisensteinTruncationSourceHypotheses (T₀ : V fam.T) (vol : Idx → ℝ) (P : Idx)
    (E : Param[P] → Fun) (Φ : Fun) {n m : ℕ} (ec : (Fin n → ℂ) ≃ₗ[ℂ] Param[P])
    (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  (∀ (hKM : ∀ J : Idx, IsIwasawaCompact ((low[J]).p (low[J]).bot) (KM[J])),
    ∀ J : Idx, J ≠ fam.top → J.val.Nonempty → ∀ (x : Fin n → ℝ) (I : Idx) (hI : I ≤ J)
      (EI : Fun) (s : Finset (ComplexCharacterParameter F (fam.P I)))
      (φI : ComplexCharacterParameter F (fam.P I) → Fun),
      fam.IsWeakConstantTerm hsmooth Kinf rho I (E (ec (imaginarySlice x))) EI →
      fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc
        (fam.isIwasawaCompact_index hK I) EI s φI →
      ∀ (y : fam.relativeSimpleRoots J → ℝ) (k : K),
        (low[J]).IsSquareIntegrableOrthogonal (KM[J])
          ((low[J]).isIwasawaCompact_index (hKM J) (fam.intrinsicStandardIndex J I hI)).isCompact
          (rhoM[J]) (hsM[J]) (hcM[J]) (fam.intrinsicStandardIndex J I hI)
          (fam.normalizedRelativeLeviSlice y k
            (EI - ∑ lam ∈ s, (fam.isIwasawaCompact_index hK I).parameterTwist (φI lam) lam))) ∧
  (∃ Rg : ℝ, ∀ δ : ℝ, 0 < δ → ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ →
    ∀ J : Idx, J ≠ fam.top → J.val.Nonempty →
    ∃ (Mb εb : ℝ) (p : ℕ), 0 < Mb ∧ 0 < εb ∧
      ∀ x ∈ B₀, ∀ χ χΦ : Fun,
        fam.IsWeakConstantTerm hsmooth Kinf rho J (E (ec (imaginarySlice x))) χ →
        fam.IsWeakConstantTerm hsmooth Kinf rho J Φ χΦ →
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter Rg (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ∀ g ∈ fam.characteristicShellPoints J hK C T₀ (eT.symm t) (eT.symm s),
          ‖E (ec (imaginarySlice x)) g.val‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
            ‖Φ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * (1 + ‖t‖) ^ p) ∧
            ‖E (ec (imaginarySlice x)) g.val - χ g.val‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖))) ∧
            ‖Φ g.val - χΦ g.val‖ ≤
              ‖fam.minimalShellHalfModulus hK g.val‖ * (Mb * Real.exp (-(εb * ‖t‖)))) ∧
  (∀ e₀ : (Fin n → ℝ) → ∀ Q : Idx, fam.UnitaryPairingExpansion Q,
    (∀ x, fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
      (E (ec (imaginarySlice x))) Φ (e₀ x)) →
    ∃ Rm : ℝ, ∀ δ : ℝ, 0 < δ → ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ →
      fam.HasWeakShellRemainderData hK C eT fam.bot T₀ Rm vol
        (fun x q => E (ec (imaginarySlice x)) ((Quotient.out q : normOneSubgroup F G) :
          AdelicGroupPoints F G))
        (fun q => Φ ((Quotient.out q : normOneSubgroup F G) : AdelicGroupPoints F G)) e₀ δ B₀) ∧
  ∃ U₀ : Set (Fin n → ℝ), IsOpen U₀ ∧ Dense U₀ ∧
    ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ U₀ →
      Integrable (fun y : QG =>
        (∫ x, (β x : ℂ) * E (ec (imaginarySlice x))
          ((Quotient.out y : normOneSubgroup F G) : AdelicGroupPoints F G)) *
          starRingEnd ℂ (Φ ((Quotient.out y : normOneSubgroup F G) : AdelicGroupPoints F G)))
        QHaar ∧
      ∫ y, (∫ x, (β x : ℂ) * E (ec (imaginarySlice x))
          ((Quotient.out y : normOneSubgroup F G) : AdelicGroupPoints F G)) *
          starRingEnd ℂ (Φ ((Quotient.out y : normOneSubgroup F G) : AdelicGroupPoints F G))
        ∂QHaar = 0

/-- Weak remainder data at one threshold persist at every larger threshold. -/
theorem HasWeakShellRemainderData.mono {m n : ℕ} {eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)} {Q : Idx}
    {T₀ : V fam.T} {R R' : ℝ} {vol : Idx → ℝ} {u : (Fin n → ℝ) → QG → ℂ} {v : QG → ℂ}
    {data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I} {δ : ℝ}
    {B₀ : Set (Fin n → ℝ)} (h : fam.HasWeakShellRemainderData hK C eT Q T₀ R vol u v data δ B₀)
    (hR : R ≤ R') : fam.HasWeakShellRemainderData hK C eT Q T₀ R' vol u v data δ B₀ := by
  obtain ⟨u₀, v₀, M, ε, B, ε', p, hu, hv, hM, hε, hB, hε', H⟩ := h
  exact ⟨u₀, v₀, M, ε, B, ε', p, hu, hv, hM, hε, hB, hε', fun x hx t ht s hs hreg hst =>
    H x hx t ht s hs ⟨hreg.1, fun α hα => hR.trans (hreg.2 α hα)⟩ hst⟩

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open StandardParabolicFamily GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints
  AdelicSiegelFactors ArthurTruncation ImaginaryAxis Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- **The analytic source inputs for every proper source.** For every standard family of
positive relative rank; every subgroup `K` with minimal Iwasawa coverage that is a maximal compact
subgroup, with maximal compact inverse images in the standard Levi factors and positive torus
compatibility; compact factors `C` with compact subgroup `K`, the rational coverings (7.1) and the
Siegel covering at the base point `T₀`; Haar weights `vol`; every proper standard source `P`; every
closed matrix embedding `rho`; every logarithmically square-integrable automorphic `Φ`; every
square-integrable inducing form `φ` of `P` with Iwasawa coverage for `P`, a root presentation `r`
of `P` and a family `E` whose scalar evaluations `λ ↦ E λ g` are meromorphic on the whole
parameter space in linear coordinates with domain of holomorphy a set `DE` containing the
imaginary parameters (`IsMeromorphicInCoordinatesOn`, so they are holomorphic at every imaginary
parameter), and which equals the Eisenstein series of `φ` on the regular parameters of `r` beyond
some bound; and all coordinates `e`, `ec`, `eT` with
`ec (imaginarySlice x) = imaginaryParameter (e x)`, the four inputs
`EisensteinTruncationSourceHypotheses` hold. -/
def EisensteinTruncationSourceHypothesesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G),
    (simpleRelativeRoots fam.i fam.ν).Nonempty →
  ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (T₀ : V fam.T) (vol : StandardIndex F G fam.i fam.ν → ℝ),
    IsMaximalCompactSubgroup F G K →
    (∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
    C.compactSubgroup = K → IsRationalCovering C →
    IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ →
    fam.IsTruncationHaarWeight hK vol →
  ∀ P : StandardIndex F G fam.i fam.ν, P ≠ fam.top →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (Φ φ : AdelicGroupPoints F G → ℂ),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    (_ : Mono r.data.i.hom.hom.left) (_ : Fintype (relativeWeylGroup r.data.i))
    (_ : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (fam.P P))),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P))
    (ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P P))
    (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)),
    (∀ x, ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (e x)) →
    fam.EisensteinTruncationSourceHypotheses hK C rho hsmooth hcalc T₀ vol P E Φ ec eT

set_option maxHeartbeats 4000000 in
/-- **The inductive step from the source inputs.** `EisensteinWeakBruhatConstantTermStatement`,
`EisensteinImaginaryContinuationStatement`, `ProperEisensteinNormOneOrthogonalityStatement` and
`EisensteinTruncationSourceHypothesesStatement` imply `SiegelCompactTruncationInductionStepStatement`.
The on-axis inducing part (`onAxisEqualLeviInducingPartFromBruhat` with
`onAxisProperTargetBruhatFromEisenstein`) gives labels `L`, pairing data `e₀`, a domain `D` and the
holomorphic regularized pairing `f` (`eisensteinLabelledPairingData`); `eisensteinCentralContinuity`
gives the central covariance, the continuity and the integrability; the lower estimates
(`lowerInductionEstimate_cutoff`) and the inputs (e), (g), (m) give the comparable increments
(`eisensteinComparableIncrements`) above a threshold `R₀` that also bounds `Rg`, `Rm`, `1` and the
simple-root values of `T₀`; input (a), the tested decay of `f` and the joint continuity of `E` give
the tested limit (`testedTruncationLimitOfWavePackets`); `truncationAnalyticAssembly` concludes. -/
theorem siegelCompactTruncationInductionStep_of_sourceHypotheses
    (hWB : EisensteinWeakBruhatConstantTermStatement)
    (hCont : EisensteinImaginaryContinuationStatement)
    (hOrth : ProperEisensteinNormOneOrthogonalityStatement)
    (hSrc : EisensteinTruncationSourceHypothesesStatement) :
    SiegelCompactTruncationInductionStepStatement := by
  classical
  intro F _ _ G _ _ _ fam hroot hlow K hK C T₀ vol hMax hLevi hpos hC hcov hsiegel hvol P hP N d
    rho hsmooth hcalc hrho Φ φ hΦ hφ _ hKP r hi hW hF hA hT E DE hDE hmero hreg n nT nZ e ec eT eZ
    ix hec
  have hix : ix = imaginarySlice := by
    funext x j
    exact mul_comm _ _
  clear_value ix
  subst hix
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (fam.standardIndex_eq_top_of_rank_zero rho hrho P) hP
    · exact h0
  obtain ⟨hE, ⟨Rg, hg⟩, hm, U₀, hU₀o, hU₀d, hpacket⟩ :=
    hSrc F G fam hroot K hK C T₀ vol hMax hLevi hpos hC hcov hsiegel hvol P hP rho hsmooth hcalc
      hrho Φ φ hΦ hφ hKP r hi hW hF hA hT E DE hDE hmero hreg e ec eT hec
  have hInd : OnAxisEqualLeviEisensteinInducingPartStatement :=
    onAxisEqualLeviInducingPartFromBruhat hWB intertwiningSquareIntegrableExpansion
      (onAxisProperTargetBruhatFromEisenstein hCont intertwiningSquareIntegrableExpansion hOrth)
  obtain ⟨L, e₀, D, f, hne, hDo, hDd, hDU, hexp, hfT, hdecay⟩ :=
    fam.eisensteinLabelledPairingData hInd hK hMax hLevi hpos rho hN hrho hsmooth hcalc vol P φ Φ
      hP hφ hΦ r hi hW hF hA hT E DE hDE hmero hreg ec e hec eT
  obtain ⟨⟨a, b, hcentral⟩, hcontA⟩ :=
    fam.eisensteinCentralContinuity hK C rho hsmooth hcalc hMax hrho hC hcov T₀ P φ hφ hKP r hA hT
      E DE hDE hmero hreg ec e hec Φ hΦ
  have hKM : ∀ J : StandardIndex F G fam.i fam.ν,
      IsIwasawaCompact ((fam.intrinsicStandardFamily J).p (fam.intrinsicStandardFamily J).bot)
        (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) :=
    fun J => (fam.intrinsicStandardCompact J (K := K) hK hLevi hpos).1
  have hlowCI : ∀ J : StandardIndex F G fam.i fam.ν, J ≠ fam.top → J.val.Nonempty →
      ∃ (CM : CompactFactors F (fam.M J)
          (Standard.unipotentScheme (fam.intrinsicStandardFamily J).i
            (fam.intrinsicStandardFamily J).ν ∅)
          (Standard.leviScheme (fam.intrinsicStandardFamily J).i
            (fam.intrinsicStandardFamily J).ν ∅))
        (volM : StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
          (fam.intrinsicStandardFamily J).ν → ℝ),
        IsRationalCovering CM ∧ (fam.intrinsicStandardFamily J).IsTruncationHaarWeight (hKM J) volM ∧
        (fam.intrinsicStandardFamily J).TruncationEstimateAtStatement (hKM J) CM
          (fam.intrinsicLeviTruncationParameter J T₀) volM := by
    intro J hJ _
    obtain ⟨CL, -, hratL, H⟩ := fam.lowerInductionEstimate_cutoff J (K := K)
      (lt_of_le_of_ne (fam.le_top J) hJ) hK C T₀ hLevi hpos hC hcov hsiegel hlow (hKM J)
    obtain ⟨volM, hvolM⟩ := (fam.intrinsicStandardFamily J).exists_isTruncationHaarWeight (hKM J)
    exact ⟨CL, volM, hratL, hvolM, H volM hvolM⟩
  obtain ⟨R₁, hR₁, hCI⟩ :=
    fam.eisensteinComparableIncrements hK C rho hsmooth hcalc intertwiningSquareIntegrableExpansion
      hWB hCont hN hrho hMax hLevi hC hcov hKM hvol T₀ hlowCI P φ hφ hKP r hA hT E DE hDE hmero
      hreg ec e hec eT Φ hΦ
  obtain ⟨Rm, hRm⟩ := hm e₀ fun x => (hexp x).1
  obtain ⟨M, hM⟩ := ((fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i
    fam.ν).image fun α => eval fam.T α T₀).bddAbove
  let R₀ : ℝ := max (max R₁ Rm) (max Rg (max 1 M))
  have hR₁R₀ : R₁ ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRmR₀ : Rm ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRgR₀ : Rg ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1R₀ : (1 : ℝ) ≤ R₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMR₀ : M ≤ R₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hregRg {T : V fam.T} (hT : fam.IsRegularTruncationParameter R₀ T) :
      fam.IsRegularTruncationParameter Rg T := ⟨hT.1, fun α hα => hRgR₀.trans (hT.2 α hα)⟩
  let U := {x : Fin n → ℝ | ec (imaginarySlice x) ∈ fam.genericParameterRegion P L}
  have hUo : IsOpen U := by
    change IsOpen {x : Fin n → ℝ | ec (imaginarySlice x) ∈ fam.genericParameterRegion P L}
    rw [← hDU]
    exact hDo.preimage continuous_imaginarySlice
  have hUd : Dense U := by
    obtain ⟨_, _, _, hd⟩ := fam.open_dense_genericParameterRegion P L ec hne
    exact hd
  have hUmem {x : Fin n → ℝ} (hx : x ∈ U) : imaginarySlice x ∈ D := by
    change x ∈ imaginarySlice ⁻¹' D
    rwa [hDU]
  have hinc := hCI R₀ hR₁R₀ (fun α hα => (hM ⟨α, hα, rfl⟩).trans hMR₀) L e₀ D f hDo hDU
    (fun x _ => hexp x) (fun T _ => hcontA T 1) (fun T _ => ⟨(hfT T).1, fun x _ => (hfT T).2.2 x⟩)
    (fun J hJ hJn x _ I hI EI s φI h1 h2 y k => hE hKM J hJ hJn x I hI EI s φI h1 h2 y k)
    (fun δ hδ B₀ _ hB =>
      StandardParabolicFamily.HasWeakShellRemainderData.mono fam hK C (hRm δ hδ B₀ hB) hRmR₀)
    (fun δ hδ B₀ _ hB J hJ hJn => by
      obtain ⟨Mb, εb, p, hMb, hεb, H⟩ := hg δ hδ B₀ hB J hJ hJn
      exact ⟨Mb, εb, p, hMb, hεb, fun x hx χ χΦ h1 h2 t ht s hs hreg' hst g hgs =>
        H x hx χ χΦ h1 h2 t ht s hs (hregRg hreg') hst g hgs⟩)
  have hfin : FiniteDimensional ℝ (RealCharacterDual F (fam.P fam.top)) :=
    LinearEquiv.finiteDimensional eZ.symm
  have hcover := fam.truncationRegion_covering_of_siegelCovering hK hC hsiegel
  have hDx : ∀ x, imaginaryParameter F (fam.P P) (e x) ∈ DE := fun x => hDE ⟨e x, rfl⟩
  have hjoint0 := eisensteinImaginaryJointContinuityReduction eisensteinJointRootHyperplane
    F G (fam.P P) (fam.M P) (fam.U P) (fam.A P) (fam.p P) (fam.iU P) (fam.l P) (fam.a P) r hA hT
    fam.connectedReductive (fam.isUnipotentRadical P) K hKP rho hsmooth hcalc φ hMax hrho hφ
    E DE hDE hmero hreg n e
  have hjoint : Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      E (ec (imaginarySlice z.1)) z.2 := by
    have heq : (fun z : (Fin n → ℝ) × AdelicGroupPoints F G => E (ec (imaginarySlice z.1)) z.2) =
        fun q : (Fin n → ℝ) × AdelicGroupPoints F G =>
          E (imaginaryParameter F (fam.P P) (e q.1)) q.2 := by
      funext q
      rw [hec]
    rw [heq]
    exact hjoint0
  have hinv : ∀ x, IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G)
      (E (ec (imaginarySlice x))) := fun x => by
    rw [hec x]
    exact eisensteinContinuation_leftRationalInvariant hKP hφ.1.1 (fam.isUnipotentRadical P) r
      hA hT fam.connectedReductive hmero hreg (hDx x)
  have hdense : Dense (U₀ ∩ U) := hU₀d.inter_of_isOpen_left hUd hU₀o
  have hfcont : ∀ T, fam.IsRegularTruncationParameter R₀ T →
      ContinuousOn (fun x => f T (imaginarySlice x)) U := fun T _ =>
    (hfT T).1.continuousOn.comp continuous_imaginarySlice.continuousOn fun _ hx => hUmem hx
  have htest := fam.testedTruncationLimitOfWavePackets hroot hfin hK C T₀ eT
    (fun x => E (ec (imaginarySlice x))) Φ f R₀ U (U₀ ∩ U) hC hcov hcover hjoint hinv
    hΦ.1.2.1.1 hΦ.1.1 hUo (hU₀o.inter hUo) inter_subset_right hdense hfcont hinc
    (fun β hβ hβc hβU => hpacket β hβ hβc (hβU.trans inter_subset_left))
    (fun δ hδ β hβ hβc hβU => hdecay δ hδ β hβ hβc (hβU.trans inter_subset_right))
  obtain ⟨R, expansion, omegaExt, Dω, -, hR, -, -, hexpZ, hω, hest⟩ :=
    fam.truncationAnalyticAssembly hroot hK C T₀ vol P rho hsmooth hcalc ec eT eZ E Φ R₀ L e₀ D f
      a b (lt_of_lt_of_le one_pos h1R₀) hne hDo hDd hDU hcentral (fun x _ => hexp x)
      (fun T _ => hcontA T 1) (fun T _ => ⟨(hfT T).1, (hfT T).2.1, fun x _ => (hfT T).2.2 x⟩)
      hinc htest
  exact ⟨R, L, expansion, omegaExt, Dω, hR, hUo, hUd, hexpZ, hω, hest⟩

/-- **Reduction of the Eisenstein truncation estimate** (Delorme 2023, Theorem 7.1).
`EisensteinTemperedTruncationEstimateStatement` follows from Delorme's (4.3)
(`EisensteinWeakBruhatConstantTermStatement`), the continuation of Eisenstein series near the
imaginary axis (`EisensteinImaginaryContinuationStatement`), Delorme's (4.6) on the norm-one
quotient (`ProperEisensteinNormOneOrthogonalityStatement`) and the analytic source inputs
`EisensteinTruncationSourceHypothesesStatement`. -/
def EisensteinTemperedTruncationEstimateReductionStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  ProperEisensteinNormOneOrthogonalityStatement → EisensteinTruncationSourceHypothesesStatement →
  EisensteinTemperedTruncationEstimateStatement

/-- The inductive step `siegelCompactTruncationInductionStep_of_sourceHypotheses` and the rank
induction `eisensteinTemperedTruncationEstimate_of_siegelInductionStep` prove
`EisensteinTemperedTruncationEstimateReductionStatement`. -/
theorem eisensteinTemperedTruncationEstimateReduction :
    EisensteinTemperedTruncationEstimateReductionStatement :=
  fun hWB hCont hOrth hSrc => eisensteinTemperedTruncationEstimate_of_siegelInductionStep
    (siegelCompactTruncationInductionStep_of_sourceHypotheses hWB hCont hOrth hSrc)

end Langlands.Global
