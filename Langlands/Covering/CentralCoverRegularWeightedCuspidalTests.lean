import Langlands.Covering.CentralCoverWeightedCuspidalValues

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I : StandardIndex F G fam.i fam.ν}
  {C : Type w} [Fintype C]

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q)
  [Fintype (relativeWeylGroup fam.i)] [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hG : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hG)
  (φ : C → E → ℂ)

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B₀" => fam.indexOfSimpleRoots ∅
local notation "PI" => ComplexCharacterParameter F (fam.P I)
local notation "ES" => fun (c : C) lam => eisensteinSeries hK π σ (φ c) lam

set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

local notation "ML[" J "]" => fam.M J
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML[J] G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift qL[J] hσ
local notation "μL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) (isRationalLift_coverPullback qL[J] hσ)
local notation "pair[" J "]" => coverLeviTestPairing fam J hπ hσ
local notation "integrand[" J "]" => coverLeviTestIntegrand fam J hσ

/-- A fixed finite family of inducing sections admits one regular threshold
and one competing polynomial for all scalar linear combinations. -/
def CoverRegularWeightedCuspidalTestsStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := hN
  have := hrho
  IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p B₀) K →
  (∀ c, IsCoverAutomorphicFunctionOn hG hcalc π
    (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (j.representedRadicalLift I))
    (K.comap (ofInfinite F G).toMonoidHom) rho (φ c)) →
  ∃ (R : ℝ) (data : ∀ J : Idx, CompetingWeylExponents fam I J 1) (m : ∀ J, Fin (data J).size → ℕ),
    ∀ lam, (fam.rootPresentation I).IsRegularParameter hA hT R lam → ∀ coeff : C → ℂ,
    ∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F ML[J])), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL[J] → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F ML[J] (fam.leviSmooth J)) πL[J] (σL[J]).range H
        (rho.restrict qL[J]) ψ → IsCoverCuspidal πL[J] σL[J] ψ →
      let ct := j.constantTerm J (∑ c, coeff c • ES c lam)
      (∀ y : E, Integrable (integrand[J] ψ y ct) μL[J]) ∧
      ∀ a : RealCharacterDual F (fam.P J), aeval (leftTranslationEnd ((s J).lift (ofAdd a)))
        (coverCompetingTestPolynomial (data J) (m J) lam a)
          (pair[J] ψ ct - ∑ c, coeff c • pair[J] ψ
            (coverNestedTestInput (π := π) hK (jJ := j.representedRadicalLift J) (φ c) lam)) = 0

set_option maxHeartbeats 4500000 in
theorem coverRegularWeightedCuspidalTests : CoverRegularWeightedCuspidalTestsStatement
    j hπ hσ s hK rho hN hrho hG hcalc φ := by
  intro hKmax hKmin hφ
  classical
  have : Finite Idx := fam.finite_standardIndex
  let := Fintype.ofFinite Idx
  have hBruhat (c : C) (J : Idx) := coverCompetingBruhatTest hπ hσ hK
    (j.isLift_representedRadicalLift I) (j.isLift_representedRadicalLift J) (s J).base (s J).lift
    rho hG hcalc hKmin hN hrho hKmax (s J).mem (s J).log (s J).projects (φ c) (hφ c)
  choose Rb data m hEq using hBruhat
  have hCont (c : C) := coverEisensteinRegularContinuity F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.rootPresentation I) hA hT fam.connectedReductive
    (fam.isUnipotentRadical I) E π σ (j.representedRadicalLift I) hπ hσ (j.isLift_representedRadicalLift I)
    K hK rho (φ c) (hφ c).2.1.1 (hφ c).1 (hφ c).2.2.2.2
  choose Rc hRc using hCont
  let R := (∑ c, |Rc c|) + ∑ z : C × Idx, |Rb z.1 z.2|
  have hR1 (c : C) : Rc c ≤ R := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun c => |Rc c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hR2 (c : C) (J : Idx) : Rb c J ≤ R := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun z : C × Idx => |Rb z.1 z.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (c, J))).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  let d' (J : Idx) := concatCompetingExponents (fun c => data c J)
  let m' (J : Idx) := concatCompetingDegree (fun c => data c J) (fun c => m c J)
  refine ⟨R, d', m', ?_⟩
  intro lam hreg coeff J H hH ψ hψ hCusp ct
  let rad := fam.iU J ≫ fam.p J
  let piece (c : C) := coverSubgroupConstantTerm rad (j.representedRadicalLift J) (ES c lam)
  have hTest (c : C) := hEq c J lam
    (ParabolicRootPresentation.IsRegularParameter.mono (fam.rootPresentation I) hA hT (hR2 c J) hreg) H hH ψ hψ hCusp
  have hct (c : C) : Continuous (ES c lam) := (hRc c lam
    (ParabolicRootPresentation.IsRegularParameter.mono (fam.rootPresentation I) hA hT (hR1 c) hreg)).1
  have hRat (c : C) : IsLeftInvariantUnder σ.range (ES c lam) :=
    eisensteinSeries_leftRationalInvariant hK hσ (j.isLift_representedRadicalLift I) (hφ c).1
      (fam.isCompatible I).levi (fam.isUnipotentRadical I) lam
  let := fam.compactSpace_radicalRationalQuotient J
  have hCT : ct = ∑ c, coeff c • piece c := by
    change j.constantTerm J (∑ c, coeff c • ES c lam) = _
    rw [← j.coverSubgroupConstantTerm_representedRadicalLift]
    funext y
    have heq : (∑ c, coeff c • ES c lam) = fun x => ∑ c, coeff c * ES c lam x := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, coverSubgroupConstantTerm_finset_sum]
    · simp only [piece, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rad]
    · exact fun c _ => integrable_coverSubgroupConstantTermIntegrand rad
        (j.isLift_representedRadicalLift J) (hRat c) (hct c) y
  have hPair : pair[J] ψ ct = ∑ c, coeff c • pair[J] ψ (piece c) := by
    rw [hCT, coverLeviTestPairing_finsetSum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      funext y
      unfold coverLeviTestPairing
      rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    · intro c _ y
      rw [map_smul]
      exact ((hTest c).1 y).1.smul (coeff c)
  refine ⟨fun y => ?_, fun a => ?_⟩
  · rw [hCT, map_sum]
    exact integrable_finsetSum' Finset.univ fun c _ => by
      rw [map_smul]
      exact ((hTest c).1 y).1.smul (coeff c)
  · let trans := leftTranslationEnd ((s J).lift (ofAdd a))
    let P := coverCompetingTestPolynomial (d' J) (m' J) lam a
    let ev := aeval trans P
    have hP : P = ∏ c : C, coverCompetingTestPolynomial (data c J) (m c J) lam a :=
      coverCompetingTestPolynomial_concat _ _ _ _
    let rhs (c : C) := pair[J] ψ
      (coverNestedTestInput (π := π) hK (jJ := j.representedRadicalLift J) (φ c) lam)
    have hEach (c : C) : ev (pair[J] ψ (piece c)) = ev (rhs c) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      change aeval trans P (pair[J] ψ (piece c) - rhs c) = 0
      rw [hP, ← Finset.prod_erase_mul _ _ (Finset.mem_univ c), map_mul, Module.End.mul_apply]
      rw [show aeval trans (coverCompetingTestPolynomial (data c J) (m c J) lam a)
        (pair[J] ψ (piece c) - rhs c) = 0 from (hTest c).2 a, map_zero]
    change ev (pair[J] ψ ct - ∑ c, coeff c • rhs c) = 0
    rw [hPair]
    simp only [map_sub, map_sum, map_smul, hEach, sub_self]

end Langlands.Covering.CentralCover
