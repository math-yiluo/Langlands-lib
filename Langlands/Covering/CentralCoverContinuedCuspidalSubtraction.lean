import Langlands.Covering.CentralCoverContinuedTranslation
import Langlands.Covering.CentralCoverInducingTestContinuation
import Langlands.Global.AdelicEisensteinRegularRegion

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Aubert.General.RationalPointFamily

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q J : StandardIndex F G fam.i fam.ν}
  [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {K : Subgroup (AdelicGroupPoints F G)} (hKI : IsIwasawaCompact (fam.p I) K)
  (hKQ : IsIwasawaCompact (fam.p Q) K) (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E} (hjI : IsUnipotentLift π σ _ jI)
  {jQ : parabolicUnipotentImage F (fam.p Q) (fam.iU Q) →* E} (hjQ : IsUnipotentLift π σ _ jQ)
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjJ : IsUnipotentLift π σ _ jJ)
  (w : normalizerPoints fam.i)
  (s₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) (isRationalLift_coverPullback qL hσ)
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ
local notation "CT" => coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ
local notation "jQ'" => coverRepresentedRadicalLift (fam.iU Q) jQ
local notation "wW" => (QuotientGroup.mk w : relativeWeylGroup fam.i)
local notation "A" => RealCharacterDual F (fam.P J)
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

variable {n k : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P I))
  (b : ComplexCharacterParameter F (fam.P I) →ₗ[ℂ] ComplexCharacterParameter F (fam.P Q))
  (D : Set (Fin n → ℂ)) (φ : E → ℂ) (E' : (Fin n → ℂ) → E → ℂ)
  (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin n → ℂ) → ℂ)

set_option maxHeartbeats 2000000 in
/-- The selected Weyl subtraction of the continued Eisenstein cuspidal tests
satisfies the same competing translation equation on the common regular domain. -/
def CoverContinuedCuspidalSubtractionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := hKmin
  have := hjI
  have := hjQ
  have := hjJ
  have := hN
  have := hrho
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i wW α ∈ Q.val) →
  (∀ α ∈ Q.val, schemeWeylCharacterAction fam.i wW⁻¹ α ∈ I.val) →
  IsMaximalCompactSubgroup F G K →
  (∀ a, s₀ a ∈ fam.positiveSplitComponent J) →
  (∀ a : Multiplicative A, characterLog F (fam.P J) (s₀ a) = a.toAdd) →
  (∀ a, π (s a) = map F (fam.P J) G (fam.p J) (s₀ a)) →
  IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) Kinf rho φ →
  (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU Q) (fam.l Q) jQ)
    Kinf rho (ψ i)) →
  IsOpen D → Dense D → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (coeff i) D) →
  (∃ R : ℝ, ∀ z, (r).IsRegularParameter hA hT R (e z) → E' z = eisensteinSeries hKI π σ φ (e z)) →
  (∃ R : ℝ, ∀ z, (r).IsRegularParameter hA hT R (e z) →
    intertwiningIntegral hKI π σ (fam.iU I) (fam.iU Q ≫ fam.p Q) jQ' w.val φ (e z) =
      parameterTwist hKQ π (∑ i, coeff i z • ψ i) (b (e z))) →
  ∃ (data : CompetingWeylExponents fam I J wW) (m : Fin data.size → ℕ),
    ∀ (H : Subgroup (InfiniteAdelicGroupPoints F ML)), CompactIwasawa.IsMaximalCompact H →
    ∀ test : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) test →
      IsCoverCuspidal πL σL test →
      (∀ x : E, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => pair test (CT (E' z)) x) D) →
      ∀ z ∈ D, let rhs := open Classical in
        if J ≤ Q then CT (parameterTwist hKQ π (∑ i, coeff i z • ψ i) (b (e z))) else 0
      (∀ x, Integrable (integrand test x rhs) μL) ∧
      ∀ a : A, aeval (leftTranslationEnd (s (ofAdd a))) (coverSelectedTestPolynomial w data m (e z) a)
        (pair test (CT (E' z)) - pair test rhs) = 0

set_option maxHeartbeats 3300000 in
theorem coverContinuedCuspidalSubtraction : CoverContinuedCuspidalSubtractionStatement
    hπ hσ hKI hKQ hKmin hjI hjQ hjJ w s₀ s rho hN hrho hsmooth hcalc e b D φ E' ψ coeff := by
  intro hIQ hQI hKmax hmem hlog hproj hφ hψ hDo hDd hc hE hM
  classical
  obtain ⟨Re, he⟩ := hE
  obtain ⟨Rm, hm⟩ := hM
  let hjQ' := isUnipotentLift_coverRepresentedRadicalLift (fam.iU Q) jQ hjQ
  obtain ⟨Rs, data, m, htest⟩ := coverSelectedBruhatTest hπ hσ hKI hjI hjJ s₀ s rho hsmooth hcalc
    w hjQ' hKmin hN hrho hIQ hQI hKmax hmem hlog hproj φ hφ
  refine ⟨data, m, fun H hH test htestA hCusp hEtest => ?_⟩
  let rhs (z : Fin n → ℂ) := if J ≤ Q then CT (parameterTwist hKQ π (∑ i, coeff i z • ψ i) (b (e z))) else 0
  let F' (z : Fin n → ℂ) := pair test (CT (E' z)) - pair test (rhs z)
  have hInd (x : E) := coverInducingTestContinuation hπ hσ hjQ hjJ rho hN hsmooth hcalc Kinf hKQ
    (b.comp e.toLinearMap) D ψ coeff hDo hDd hc hψ H hH test htestA hCusp x
  have hF (x : E) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => F' z x) D := by
    have h₁ := (hEtest x).add ((hInd x).1.neg)
    rw [inter_self] at h₁
    refine h₁.congr_domain fun _ _ => ?_
    simp only [F', Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, rhs, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
  let R := max Re (max Rm Rs)
  let W := {z | (r).IsRegularParameter hA hT R (e z)}
  have hWo : IsOpen W := (r).isOpen_regularParameter_inCoordinates hA hT R e
  have hWne : W.Nonempty := (r).nonempty_regularParameter_inCoordinates hA hT R e
  intro z hz
  refine ⟨fun x => (hInd x).2 z, fun a => ?_⟩
  let P (z : Fin n → ℂ) := coverSelectedTestPolynomial w data m (e z) a
  have hP := coverSelectedTestPolynomial_entire w data m e.toLinearMap a
  have hB : ∃ B, ∀ t, (P t).natDegree < B := by
    refine ⟨(∑ i, (m i + 1)) + 1, fun t => ?_⟩
    simp only [P, coverSelectedTestPolynomial_natDegree, Nat.lt_succ_self]
  refine coverContinuedTranslation D F' P (s (ofAdd a)) hDo hDd hF hP hB W hWo hWne ?_ z hz
  intro y hy
  have hyRe := ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) hy.1
  have hyRm := ParabolicRootPresentation.IsRegularParameter.mono r hA hT
    ((le_max_left _ _).trans (le_max_right _ _)) hy.1
  have hyRs := ParabolicRootPresentation.IsRegularParameter.mono r hA hT
    ((le_max_right _ _).trans (le_max_right _ _)) hy.1
  have hRaw := hm y hyRm
  have hRhs : coverNestedIntertwinedTestInput hKI (π := π) (σ := σ) (jJ := jJ) w (jQ := jQ') φ (e y) = rhs y := by
    simp only [coverNestedIntertwinedTestInput, rhs, hRaw]
  simpa only [P, F', he y hyRe, hRhs] using (htest (e y) hyRs H hH test htestA hCusp).2 a

end Langlands.Covering.CentralCover
