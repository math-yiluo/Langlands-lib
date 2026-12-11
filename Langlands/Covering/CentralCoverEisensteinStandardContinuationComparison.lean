import Langlands.Covering.CentralCoverEisensteinFarRegionComparison
import Langlands.Covering.CentralCoverEisensteinContinuationTests
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Global.AdelicIntertwiningParameterShift

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Set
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
local notation "jR[" J "]" => j.representedRadicalLift J
local notation "wW" => (QuotientGroup.mk w : relativeWeylGroup fam.i)
local notation "wp" => weylParameter (fam.l I) c proj
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "r[" J "]" => fam.rootPresentation J
set_option quotPrecheck false in
local notation "hA[" J "]" => (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

variable {n k : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P I))
  (D : Set (Fin n → ℂ)) (φ : E → ℂ) (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin n → ℂ) → ℂ)

set_option maxHeartbeats 2300000 in
/-- The continued Eisenstein series of a section for a standard Weyl pair
agrees with the weighted regular target series in the far target chamber. -/
def CoverEisensteinStandardContinuationComparisonStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left›
  have := hπ
  have := hσ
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
  (∃ R : ℝ, ∀ z, (r[I]).IsRegularParameter hA[I] hT R (e z) → ∀ g,
    intertwiningOperator hKI hKQ π σ (fam.iU I) (fam.l I) (fam.iU Q) jR[Q] c proj w.val φ (e z) g =
      ∑ i, coeff i z * ψ i g) →
  ∃ (E' : (Fin n → ℂ) → E → ℂ) (S : Set (Fin n → ℂ)), IsOpen S ∧ Dense S ∧ S ⊆ D ∧
    (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun z => E' z g) S) ∧
    (∃ R : ℝ, ∀ z, (r[I]).IsRegularParameter hA[I] hT R (e z) → E' z = eisensteinSeries hKI π σ φ (e z)) ∧
    ∃ R : ℝ, ∀ z ∈ S, (r[Q]).IsRegularParameter hA[Q] hT R (wp (e z)) →
      E' z = ∑ i, coeff i z • eisensteinSeries hKQ π σ (ψ i) (wp (e z))

set_option maxHeartbeats 7000000 in
theorem coverEisensteinStandardContinuationComparison : CoverEisensteinStandardContinuationComparisonStatement
    j hπ hσ hKI hKQ hKmin w c proj rho hN hrho hsmooth hcalc e D φ ψ coeff := by
  intro hproj hc hIQ hQI hKmax hφ hψ hDo hDd hcoeff hM
  classical
  let : IsIso c := hc.isIso
  obtain ⟨weyl, hweyl⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l Q)
    (fam.isCompatible I).levi (fam.isCompatible Q).levi c proj hproj
  let eQ := e.trans weyl
  have heQ (z : Fin n → ℂ) : eQ z = wp (e z) := LinearMap.congr_fun hweyl (e z)
  have continuation (J : Idx) [Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
      (hKJ : IsIwasawaCompact (fam.p J) K) (f : E → ℂ)
      (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π
        (parabolicCoverSubgroup σ (fam.iU J) (fam.l J) jR[J]) Kinf rho f) :=
    coverEisensteinMeromorphicContinuation F G (fam.P J) (fam.M J) (fam.U J) (fam.A J)
      (fam.p J) (fam.iU J) (fam.l J) (fam.a J) r[J] hA[J] hT fam.connectedReductive
      (fam.isUnipotentRadical J) E π σ jR[J] hπ hσ (j.isLift_representedRadicalLift J) K hKJ
      rho hN hrho hsmooth hcalc f hKmax hf
  obtain ⟨EP, hEP, hlocP⟩ := continuation I hKI φ hφ
  choose EQ hEQ hlocQ using fun i => continuation Q hKQ (ψ i) (hψ i)
  obtain ⟨SP, hSPo, hSPd, hSPmer, hSPauto, hSPtest⟩ :=
    coverEisensteinContinuationTests j hπ hσ rho hN hrho hsmooth hcalc Kinf (fun z => EP (e z))
      (fun z => by
        obtain ⟨W, hz, R, L, _, f, D', hf, hval⟩ := hlocP n e z
        exact ⟨W, hz, R, L, f, D', hf, hval⟩)
  have htarget (i : Fin k) :=
    coverEisensteinContinuationTests j hπ hσ rho hN hrho hsmooth hcalc Kinf (fun z => EQ i (eQ z))
      (fun z => by
        obtain ⟨W, hz, R, L, _, f, D', hf, hval⟩ := hlocQ i n eQ z
        exact ⟨W, hz, R, L, f, D', hf, hval⟩)
  choose SQ hSQo hSQd _ hSQauto _ using htarget
  let S := (SP ∩ ⋂ i, SQ i) ∩ D
  have hSo : IsOpen S := (hSPo.inter (isOpen_iInter_of_finite hSQo)).inter hDo
  have hSd : Dense S :=
    (hSPd.inter_of_isOpen_left (dense_iInter_of_isOpen hSQo hSQd) hSPo).inter_of_isOpen_right hDd hDo
  have hS_D : S ⊆ D := fun _ hz => hz.2
  have hS_P : S ⊆ SP := fun _ hz => hz.1.1
  have hS_Q (z : Fin n → ℂ) (hz : z ∈ S) (i : Fin k) : z ∈ SQ i := mem_iInter.mp hz.1.2 i
  have hEPagree : ∃ R : ℝ, ∀ z, (r[I]).IsRegularParameter hA[I] hT R (e z) →
      EP (e z) = eisensteinSeries hKI π σ φ (e z) :=
    hEP.imp fun _ h z hz => h (e z) hz
  choose RQ hRQ using hEQ
  let T := ∑ i, max (RQ i) 0
  have hTbound (i : Fin k) : RQ i ≤ T := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (RQ i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ i))
  have hTargetAgree : ∀ i lam, (r[Q]).IsRegularParameter hA[Q] hT T lam →
      EQ i lam = eisensteinSeries hKQ π σ (ψ i) lam := fun i lam hreg =>
    hRQ i lam fun α hα => (hTbound i).trans_lt (hreg α hα)
  obtain ⟨Rm, hm⟩ := hM
  have hRaw (z : Fin n → ℂ) (hz : (r[I]).IsRegularParameter hA[I] hT Rm (e z)) :
      intertwiningIntegral hKI π σ (fam.iU I) (fam.iU Q ≫ fam.p Q)
          (coverRepresentedRadicalLift (fam.iU Q) jR[Q]) w.val φ (e z) =
        parameterTwist hKQ π (∑ i, coeff i z • ψ i) (wp (e z)) := by
    funext g
    let b := wp (e z)
    have heq := congrArg (fun x : ℂ => hKQ.heightPower b (π g) * x) (hm z hz g)
    simp only [intertwiningOperator] at heq
    have hb : hKQ.heightPower b (π g) * hKQ.heightPower (-b) (π g) = 1 :=
      (mul_comm _ _).trans (hKQ.heightPower_neg_mul_self b (π g))
    change hKQ.heightPower b (π g) * (hKQ.heightPower (-b) (π g) * _) = _ at heq
    rw [← mul_assoc, hb, one_mul, mul_comm (hKQ.heightPower b (π g))] at heq
    simpa only [parameterTwist, coverRepresentedRadicalLift, b, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using heq
  obtain ⟨R, hR⟩ := coverEisensteinFarRegionComparison j hπ hσ hKI hKQ hKmin w c proj rho hN hrho hsmooth hcalc
    e S φ (fun z => EP (e z)) ψ coeff EQ hproj hc hIQ hQI hKmax hφ hψ hSo hSd
    (fun i => (hcoeff i).restrict_domain hSo hSd hS_D) hEPagree ⟨Rm, hRaw⟩ ⟨T, hTargetAgree⟩
    (fun z hz => hSPauto z (hS_P hz)) (fun z hz i => heQ z ▸ hSQauto i z (hS_Q z hz i))
    (fun J H hH test ht hCusp g => by
      obtain ⟨hmer, hint⟩ := hSPtest J H hH test ht hCusp g
      exact ⟨hmer.restrict_domain hSo hSd hS_P, fun z hz => hint z (hS_P hz)⟩)
  refine ⟨fun z => EP (e z), S, hSo, hSd, hS_D, fun g => (hSPmer g).restrict_domain hSo hSd hS_P,
    hEPagree, max R T, fun z hz hreg => ?_⟩
  rw [hR z hz (fun α hα => (le_max_left R T).trans_lt (hreg α hα))]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun f : E → ℂ => coeff i z • f)
    (hTargetAgree i _ fun α hα => (le_max_right R T).trans_lt (hreg α hα))

end Langlands.Covering.CentralCover
