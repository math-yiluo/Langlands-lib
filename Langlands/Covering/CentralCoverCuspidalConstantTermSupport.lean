import Langlands.Covering.CentralCoverParabolicSplitExponents
import Langlands.Covering.CentralCoverSplitExponentLocalization
import Langlands.Covering.CentralCoverFullBruhatTestPolynomial
import Langlands.Covering.CentralCoverAutomorphicCuspidalVanishing
import Langlands.Covering.CentralCoverComponentEquations

/-! Support of the exponents of a relatively cuspidal covering constant term. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator adelicDifferentialCommutator_of_smooth)

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (lifts : CoverStandardRadicalLifts fam π σ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "D" => RealCharacterDual F (fam.P J)
local notation "Λ" => ComplexCharacterParameter F (fam.P J)
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ

section Cuspidality

include hπ hσ in
/-- The split translate span of a standard constant term with vanishing lower
constant terms consists of relatively cuspidal functions. -/
theorem coverSplitSpan_isCuspidalAlong (hmem : ∀ a, s a ∈ coverPositiveSplitSubgroup fam π J)
    {f g : E → ℂ} (hfc : Continuous f) (hf : IsLeftInvariantUnder σ.range f)
    (hlow : ∀ Q, Q < J → lifts.constantTerm Q f = 0)
    (hg : g ∈ Submodule.span ℂ (Set.range fun a : Multiplicative D =>
      fun x : E => lifts.constantTerm J f (s a * x))) : lifts.IsCuspidalAlong J g := by
  intro Q hQ
  let B : Set E := Set.range s
  let V := Submodule.span ℂ ((fun b x => lifts.constantTerm J f (b * x)) '' B)
  have hNorm (b : E) (hb : b ∈ B) : CoverStandardRadicalLifts.IsLiftedLeviNormalizingPoint (π := π) J b := by
    obtain ⟨a, rfl⟩ := hb
    exact coverPositiveSplit_isLiftedLeviNormalizingPoint fam J hπ (hmem a)
  obtain ⟨T, hT, hGen⟩ := lifts.coverNestedSplitConstantTerm hπ hσ (Q := Q) (P := J) B f hQ.le hfc
    (by rintro _ ⟨b, rfl⟩ x; exact hf _ ⟨_, rfl⟩ x) hNorm
  have hV : g ∈ V := by
    unfold V B
    rw [← Set.range_comp]
    exact hg
  clear hg
  rw [← hT ⟨g, hV⟩]
  induction hV using Submodule.span_induction with
  | mem g hm =>
    obtain ⟨b, hb, rfl⟩ := hm
    rw [hGen b hb, hlow Q hQ]
    rfl
  | zero => exact map_zero T
  | add g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    change T (⟨g₁, h₁⟩ + ⟨g₂, h₂⟩) = _
    rw [map_add, ih₁, ih₂, add_zero]
  | smul z g hg ih =>
    change T (z • ⟨g, hg⟩) = _
    rw [map_smul, ih, smul_zero]

end Cuspidality

section Support

variable {Idx : Type w} (R : Finset Idx) (lab : Idx → ComplexCharacterParameter F (fam.P J))
  (m : Idx → ℕ)

set_option maxHeartbeats 1500000 in
/-- For an automorphic function whose lower constant terms vanish, the cuspidal
translation equations force the exponent labels of the given constant term. -/
def CoverCuspidalConstantTermSupportStatement : Prop :=
  have := hK
  have := hN
  have := ‹IsTopologicalGroup E›
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → Continuous s →
  (∀ a, s a ∈ coverPositiveSplitSubgroup fam π J) →
  ∀ f : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
    (K.comap (ofInfinite F G).toMonoidHom) rho f →
    (∀ Q, Q < J → lifts.constantTerm Q f = 0) →
    (∀ H : Subgroup (InfiniteAdelicGroupPoints F ML), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) ψ →
        IsCoverCuspidal πL σL ψ →
        (∀ y : E, Integrable (integrand ψ y (lifts.constantTerm J f)) μL) ∧
          ∀ a : D, aeval (leftTranslationEnd (s (ofAdd a)))
            (∏ i ∈ R, (X - C (Complex.exp (complexParameterPairing F (fam.P J) (lab i) a))) ^ (m i + 1))
            (pair ψ (lifts.constantTerm J f)) = 0) →
    ∃ (S : Finset Λ) (parts : Λ → E → ℂ), lifts.constantTerm J f = ∑ nu ∈ S, parts nu ∧
      ∀ nu ∈ S, HasCoverSplitExponent s nu (parts nu) ∧ (parts nu ≠ 0 → ∃ i ∈ R, nu = lab i)

set_option maxHeartbeats 3600000 in
theorem coverCuspidalConstantTermSupport : CoverCuspidalConstantTermSupportStatement
    fam J hπ hσ lifts hK rho hN hsmooth hcalc s R lab m := by
  intro hKmax hrho hs hmem f hf hlow hTests
  classical
  let u := lifts.representedRadicalLift J
  have hu := lifts.isLift_representedRadicalLift J
  let g := lifts.constantTerm J f
  have hG := coverAutomorphic_standardConstantTerm hπ hσ fam lifts rho hN hsmooth hcalc J hf
  obtain ⟨S, parts, hsum, hParts⟩ := coverParabolicSplitExponents fam J hπ hσ hu hK rho hN hsmooth hcalc s
    hKmax hrho hs hmem g hG
  refine ⟨S, parts, hsum, fun nu hn => ⟨(hParts nu hn).2.2, fun hne => ?_⟩⟩
  by_contra! hLab
  apply hne
  have hCusp := coverSplitSpan_isCuspidalAlong fam J hπ hσ lifts s hmem hf.2.1.1 hf.1 hlow (hParts nu hn).1
  apply coverParabolicCuspidalSeparation hπ hσ fam lifts rho hN hsmooth hcalc J u hu K hKmax hK
    (parts nu) (hParts nu hn).2.1 hCusp
  intro H hH ψ hψ hc y
  obtain ⟨hInt, hPoly⟩ := hTests H hH ψ hψ hc
  have hSpan {mu : Λ} (hm : mu ∈ S) : parts mu ∈ coverSplitTranslateSpan fam π J g :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨⟨s a, hmem a⟩, rfl⟩) (hParts mu hm).1
  have hInt' (mu : Λ) (hm : mu ∈ S) (x : E) :=
    integrable_coverLeviTest_of_mem_splitTranslateSpan fam J hπ hσ ψ hInt (hSpan hm) x
  have hPairSum : pair ψ g = ∑ mu ∈ S, pair ψ (parts mu) :=
    (congrArg (pair ψ) hsum).trans (coverLeviTestPairing_finsetSum hπ hσ S parts ψ hInt')
  have hExp (mu : Λ) (hm : mu ∈ S) : HasCoverSplitExponent s mu (pair ψ (parts mu)) := by
    obtain ⟨k, hk⟩ := (hParts mu hm).2.2
    exact ⟨k, coverLeviTestExponent fam J hπ hσ s hmem ψ (parts mu) mu k (hInt' mu hm) hk⟩
  have hLoc := coverSplitExponentLocalization fam J s R lab m S (fun mu => pair ψ (parts mu)) hExp
    (fun a => by rw [← hPairSum]; exact hPoly a) nu hn
  have hz : pair ψ (parts nu) = 0 := by
    by_contra hpart
    obtain ⟨i, hi, he⟩ := hLoc hpart
    exact hLab i hi he
  exact congrFun hz y

end Support

end Langlands.Covering.CentralCover
