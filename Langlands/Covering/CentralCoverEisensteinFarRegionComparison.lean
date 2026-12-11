import Langlands.Covering.CentralCoverContinuedCuspidalSubtraction
import Langlands.Covering.CentralCoverRegularWeightedCuspidalTests
import Langlands.Covering.CentralCoverCuspidalPolynomialUniqueness
import Langlands.Global.AdelicEisensteinNonleadingWeylTermsProof

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme.RealTorusSpace

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q : StandardIndex F G fam.i fam.ν}
  [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  [Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {K : Subgroup (AdelicGroupPoints F G)} (hKI : IsIwasawaCompact (fam.p I) K)
  (hKQ : IsIwasawaCompact (fam.p Q) K) (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (w : normalizerPoints fam.i) (c : fam.M Q ⟶ fam.M I) (proj : fam.P Q ⟶ fam.M Q)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "ML[" J "]" => fam.M J
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML[J] G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift qL[J] hσ
local notation "μL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) (isRationalLift_coverPullback qL[J] hσ)
local notation "pair[" J "]" => coverLeviTestPairing fam J hπ hσ
local notation "integrand[" J "]" => coverLeviTestIntegrand fam J hσ
local notation "rad[" J "]" => (fam.iU J ≫ fam.p J)
local notation "jR[" J "]" => j.representedRadicalLift J
local notation "CT[" J "]" => coverSubgroupConstantTerm rad[J] jR[J]
local notation "liftQ" => coverRepresentedRadicalLift (fam.iU Q) jR[Q]
local notation "wW" => (QuotientGroup.mk w : relativeWeylGroup fam.i)
local notation "wp" => weylParameter (fam.l I) c proj
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho
local notation "r[" J "]" => fam.rootPresentation J
set_option quotPrecheck false in
local notation "hA[" J "]" => (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

variable {n k : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P I))
  (D : Set (Fin n → ℂ)) (φ : E → ℂ) (E' : (Fin n → ℂ) → E → ℂ)
  (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin n → ℂ) → ℂ)
  (EQ : Fin k → ComplexCharacterParameter F (fam.P Q) → E → ℂ)

set_option maxHeartbeats 2300000 in
/-- On the common domain of automorphic continuation, sufficiently regular
target parameters give the functional equation for a standard pair. -/
def CoverEisensteinFarRegionComparisonStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left›
  have := hKmin
  have := hN
  have := hrho
  fam.l Q ≫ proj = 𝟙 (fam.M Q) → IsWeylConjugation (fam.p I) (fam.l I) (fam.p Q) (fam.l Q) w.val c →
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i wW α ∈ Q.val) →
  (∀ α ∈ Q.val, schemeWeylCharacterAction fam.i wW⁻¹ α ∈ I.val) →
  IsMaximalCompactSubgroup F G K →
  IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jR[I]) Kinf rho φ →
  (∀ i, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU Q) (fam.l Q) jR[Q])
    Kinf rho (ψ i)) →
  IsOpen D → Dense D → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (coeff i) D) →
  (∃ R : ℝ, ∀ z, (r[I]).IsRegularParameter hA[I] hT R (e z) → E' z = eisensteinSeries hKI π σ φ (e z)) →
  (∃ R : ℝ, ∀ z, (r[I]).IsRegularParameter hA[I] hT R (e z) →
    intertwiningIntegral hKI π σ (fam.iU I) rad[Q] liftQ w.val φ (e z) =
      parameterTwist hKQ π (∑ i, coeff i z • ψ i) (wp (e z))) →
  (∃ R : ℝ, ∀ i lam, (r[Q]).IsRegularParameter hA[Q] hT R lam → EQ i lam = eisensteinSeries hKQ π σ (ψ i) lam) →
  (∀ z ∈ D, Auto (E' z)) → (∀ z ∈ D, ∀ i, Auto (EQ i (wp (e z)))) →
  (∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F ML[J])), CompactIwasawa.IsMaximalCompact H →
    ∀ test : EL[J] → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F ML[J] (fam.leviSmooth J)) πL[J] (σL[J]).range H
      (rho.restrict qL[J]) test → IsCoverCuspidal πL[J] σL[J] test →
    ∀ x : E, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => pair[J] test (j.constantTerm J (E' z)) x) D ∧
      ∀ z ∈ D, Integrable (integrand[J] test x (j.constantTerm J (E' z))) μL[J]) →
  ∃ R : ℝ, ∀ z ∈ D, (r[Q]).IsRegularParameter hA[Q] hT R (wp (e z)) →
    E' z = ∑ i, coeff i z • EQ i (wp (e z))

set_option maxHeartbeats 8000000 in
theorem coverEisensteinFarRegionComparison : CoverEisensteinFarRegionComparisonStatement
    j hπ hσ hKI hKQ hKmin w c proj rho hN hrho hsmooth hcalc e D φ E' ψ coeff EQ := by
  intro hproj hc hIQ hQI hKmax hφ hψ hDo hDd hcoeff hEP hM hEQ hAutoI hAutoQ hEtest
  classical
  let : Finite Idx := fam.finite_standardIndex
  let split (J : Idx) : CoverPositiveSplitSection fam π J := (nonempty_coverPositiveSplitSection fam hπ J).some
  have hSrc (J : Idx) := coverContinuedCuspidalSubtraction hπ hσ hKI hKQ hKmin
    (j.isLift_representedRadicalLift I) (j.isLift_representedRadicalLift Q) (j.isLift_representedRadicalLift J)
    w (split J).base (split J).lift rho hN hrho hsmooth hcalc e wp D φ E' ψ coeff hIQ hQI hKmax
    (split J).mem (split J).log (split J).projects hφ hψ hDo hDd hcoeff hEP hM
  choose ds ms hs using hSrc
  obtain ⟨Rt, dt, mt, ht⟩ := coverRegularWeightedCuspidalTests j hπ hσ split hKQ rho hN hrho hsmooth hcalc
    ψ hKmax hKmin hψ
  let shiftS (x : Σ J : Idx, Fin (ds J).size) :=
    fam.chamberEmbedding x.1 (parameterRealPart F (fam.P x.1) ((ds x.1).offset x.2))
  let shiftT (x : Σ J : Idx, Fin (dt J).size) :=
    fam.chamberEmbedding x.1 (parameterRealPart F (fam.P x.1) ((dt x.1).offset x.2))
  obtain ⟨Rns, hns⟩ := eisensteinNonleadingWeylTerms F G fam I Q proj w c hproj hc hQI
    (Set.range shiftS) (Set.finite_range shiftS)
  obtain ⟨Rnt, hnt⟩ := fam.exists_regular_forall_not_isLeadingExponent Q
    (Set.range shiftT) (Set.finite_range shiftT)
  obtain ⟨Rq, hq⟩ := hEQ
  let R := max (max Rns Rnt) (max Rt Rq)
  refine ⟨R, fun z hz hreg => ?_⟩
  let m₀ := wp (e z)
  have hmono (t : ℝ) (ht : t ≤ R) : (r[Q]).IsRegularParameter hA[Q] hT t m₀ :=
    ParabolicRootPresentation.IsRegularParameter.mono r[Q] hA[Q] hT ht hreg
  have hregS := hmono Rns ((le_max_left _ _).trans (le_max_left _ _))
  have hregT := hmono Rnt ((le_max_right _ _).trans (le_max_left _ _))
  have hregt := hmono Rt ((le_max_left _ _).trans (le_max_right _ _))
  have hregq := hmono Rq ((le_max_right _ _).trans (le_max_right _ _))
  let target := ∑ i, coeff i z • EQ i m₀
  let f := E' z - target
  let A := coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc σ.range Kinf
  have hAT : Auto target := A.sum_mem (fun i _ => A.smul_mem (coeff i z) (hAutoQ z hz i))
  have hf : Auto f := A.sub_mem (hAutoI z hz) hAT
  let inx (J : Idx) := Fin (ds J).size ⊕ Fin (dt J).size
  let idx (J : Idx) := Fintype.equivFin (inx J)
  let lab (J : Idx) (i : Fin (Fintype.card (inx J))) :=
    Sum.elim (fun a => (ds J).label a (e z)) (fun a => (dt J).label a m₀) ((idx J).symm i)
  let deg (J : Idx) (i : Fin (Fintype.card (inx J))) :=
    Sum.elim (ms J) (mt J) ((idx J).symm i)
  have hNonleading (J : Idx) (i : Fin (Fintype.card (inx J))) : ¬ fam.IsLeadingExponent J (lab J i) := by
    cases hi : (idx J).symm i with
    | inl a =>
      simpa only [lab, hi, Sum.elim_inl] using
        hns (e z) hregS _ ((ds J).competing a) ((ds J).positive a) J _ _ ⟨⟨J, a⟩, rfl⟩
          (CompetingWeylExponents.chamberEmbedding_label fam (ds J) a (e z))
    | inr a =>
      simpa only [lab, hi, Sum.elim_inr] using
        hnt m₀ hregT _ ((dt J).competing a) ((dt J).positive a) J _ _ ⟨⟨J, a⟩, rfl⟩
          (CompetingWeylExponents.chamberEmbedding_label fam (dt J) a m₀)
  have hZero : f = 0 := by
    refine coverCuspidalPolynomialUniqueness j hπ hσ split rho hsmooth hcalc hN hrho hKmax ?_
      f hf (fun J => Fintype.card (inx J)) lab deg hNonleading ?_
    · let B₀ : Idx := ⟨∅, empty_subset _⟩
      have hB : fam.indexOfSimpleRoots ∅ = B₀ := Subtype.ext (by
        ext x
        change (∃ α ∈ (∅ : Finset (SimpleRoot fam.i fam.ν)), α.val = x) ↔ x ∈ (∅ : Set _)
        simp)
      change IsIwasawaCompact (fam.p B₀) K
      rwa [← hB]
    · intro J H hH test htest hCusp
      let hJ := j.isLift_representedRadicalLift J
      have hTest (x : E) := hEtest J H hH test htest hCusp x
      obtain ⟨_, hEqS⟩ := hs J H hH test htest hCusp
        (fun x => by simpa only [j.coverSubgroupConstantTerm_representedRadicalLift] using (hTest x).1) z hz
      obtain ⟨hintT, hEqT⟩ := ht m₀ hregt (fun i => coeff i z) J H hH test htest hCusp
      have hTarget : target = ∑ i, coeff i z • eisensteinSeries hKQ π σ (ψ i) m₀ := by
        unfold target
        exact Finset.sum_congr rfl fun i _ => congrArg (fun g : E → ℂ => coeff i z • g) (hq i m₀ hregq)
      have hTargetInt (x : E) : Integrable (integrand[J] test x (j.constantTerm J target)) μL[J] := by
        rw [hTarget]
        exact hintT x
      let ref := open Classical in
        if J ≤ Q then CT[J] (parameterTwist hKQ π (∑ i, coeff i z • ψ i) m₀) else 0
      let refSum := ∑ i, coeff i z • pair[J] test
        (coverNestedTestInput (π := π) hKQ (jJ := jR[J]) (ψ i) m₀)
      have hRef : pair[J] test ref = refSum := by
        funext x
        have hfac := (coverInducingTestContinuation_factorized hπ hσ (j.isLift_representedRadicalLift Q) hJ
          rho hN hsmooth hcalc Kinf hKQ ((wp).comp e.toLinearMap) D ψ coeff hDo hDd hcoeff hψ H hH
          test htest hCusp x).2 z
        simpa only [ref, refSum, m₀, LinearMap.comp_apply, LinearEquiv.coe_coe, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using hfac.2
      let u := pair[J] test (j.constantTerm J (E' z)) - pair[J] test ref
      let v := pair[J] test (j.constantTerm J target) - refSum
      let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range rad[J])) :=
        fam.compactSpace_radicalRationalQuotient J
      have hCT : j.constantTerm J f = j.constantTerm J (E' z) - j.constantTerm J target := by
        simp_rw [← j.coverSubgroupConstantTerm_representedRadicalLift]
        funext x
        unfold coverSubgroupConstantTerm
        simp only [f, Pi.sub_apply]
        exact integral_sub
          (integrable_coverSubgroupConstantTermIntegrand rad[J] hJ (hAutoI z hz).1 (hAutoI z hz).2.1.1 x)
          (integrable_coverSubgroupConstantTermIntegrand rad[J] hJ hAT.1 hAT.2.1.1 x)
      refine ⟨fun x => ?_, fun a => ?_⟩
      · rw [hCT, map_sub]
        exact ((hTest x).2 z hz).sub (hTargetInt x)
      · have hPair : pair[J] test (j.constantTerm J f) = u - v := by
          funext x
          have hLin : pair[J] test (j.constantTerm J f) x =
              pair[J] test (j.constantTerm J (E' z)) x - pair[J] test (j.constantTerm J target) x := by
            unfold coverLeviTestPairing
            rw [hCT, map_sub]
            exact integral_sub ((hTest x).2 z hz) (hTargetInt x)
          rw [hLin]
          simp only [u, v, hRef, Pi.sub_apply]
          ring
        let t := leftTranslationEnd ((split J).lift (ofAdd a))
        let p := coverSelectedTestPolynomial w (ds J) (ms J) (e z) a
        let q := coverCompetingTestPolynomial (dt J) (mt J) m₀ a
        have hProd : (∏ i : Fin (Fintype.card (inx J)),
            (X - C (Complex.exp (complexParameterPairing F (fam.P J) (lab J i) a))) ^ (deg J i + 1)) = p * q := by
          let factor (i : inx J) : ℂ[X] := (X - C (Complex.exp (complexParameterPairing F (fam.P J)
            (Sum.elim (fun l => (ds J).label l (e z)) (fun l => (dt J).label l m₀) i) a))) ^
              (Sum.elim (ms J) (mt J) i + 1)
          change (∏ i, factor ((idx J).symm i)) = _
          rw [Equiv.prod_comp, Fintype.prod_sum_type]
          rfl
        have hu : aeval t p u = 0 := by
          simpa only [t, p, u, ref, j.coverSubgroupConstantTerm_representedRadicalLift] using hEqS a
        have hv : aeval t q v = 0 := by
          simpa only [t, q, v, refSum, hTarget] using hEqT a
        change aeval t _ (pair[J] test (j.constantTerm J f)) = 0
        rw [hPair, hProd, map_sub]
        have h₁ : aeval t (p * q) u = 0 := by
          rw [mul_comm p q, map_mul, Module.End.mul_apply, hu, map_zero]
        have h₂ : aeval t (p * q) v = 0 := by
          rw [map_mul, Module.End.mul_apply, hv, map_zero]
        rw [h₁, h₂, sub_zero]
  exact sub_eq_zero.mp hZero

end Langlands.Covering.CentralCover
