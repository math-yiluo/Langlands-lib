import Langlands.Covering.CentralCoverCuspidalHomogeneousRows
import Langlands.Covering.CentralCoverEisensteinCompactComparison
import Langlands.Covering.CentralCoverEisensteinRationalCosets

/-! Entire cuspidal row values for finite weighted sums of regular covering Eisenstein series. -/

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
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {C : Type w} [Fintype C]

private def concatEquiv (data : C → CompetingWeylExponents fam I J 1) :=
  Fintype.equivFin (Σ c : C, Fin (data c).size)

/-- Concatenation of the competing Weyl factors for a finite collection of sections. -/
def concatCompetingExponents (data : C → CompetingWeylExponents fam I J 1) : CompetingWeylExponents fam I J 1 where
  size := Fintype.card (Σ c : C, Fin (data c).size)
  weyl i := (data ((concatEquiv data).symm i).1).weyl ((concatEquiv data).symm i).2
  linear i := (data ((concatEquiv data).symm i).1).linear ((concatEquiv data).symm i).2
  offset i := (data ((concatEquiv data).symm i).1).offset ((concatEquiv data).symm i).2
  competing i := (data ((concatEquiv data).symm i).1).competing ((concatEquiv data).symm i).2
  positive i := (data ((concatEquiv data).symm i).1).positive ((concatEquiv data).symm i).2
  ambient i := (data ((concatEquiv data).symm i).1).ambient ((concatEquiv data).symm i).2

/-- Degrees of the concatenated factors are the degrees at the original indices. -/
def concatCompetingDegree (data : C → CompetingWeylExponents fam I J 1)
    (m : ∀ c, Fin (data c).size → ℕ) (i : Fin (concatCompetingExponents data).size) : ℕ :=
  m ((concatEquiv data).symm i).1 ((concatEquiv data).symm i).2

/-- The concatenated polynomial is the product of the original polynomials. -/
theorem coverCompetingTestPolynomial_concat (data : C → CompetingWeylExponents fam I J 1)
    (m : ∀ c, Fin (data c).size → ℕ) (lam : ComplexCharacterParameter F (fam.P I))
    (a : RealCharacterDual F (fam.P J)) :
    coverCompetingTestPolynomial (concatCompetingExponents data) (concatCompetingDegree data m) lam a =
      ∏ c : C, coverCompetingTestPolynomial (data c) (m c) lam a := by
  let factor (z : Sigma fun c : C => Fin (data c).size) : ℂ[X] :=
    (X - Polynomial.C (Complex.exp (complexParameterPairing F (fam.P J) ((data z.1).label z.2 lam) a))) ^
      (m z.1 z.2 + 1)
  change ∏ i : Fin (Fintype.card (Σ c : C, Fin (data c).size)), factor ((concatEquiv data).symm i) = _
  rw [Equiv.prod_comp]
  change (∏ z ∈ (Finset.univ : Finset C).sigma (fun c => (Finset.univ : Finset (Fin (data c).size))), factor z) = _
  rw [Finset.prod_sigma]
  rfl

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q)
  [Fintype (relativeWeylGroup fam.i)] [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hG : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hG)
  (φ : C → E → ℂ) (weight : C → ComplexCharacterParameter F (fam.P I) → ℂ)

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B₀" => fam.indexOfSimpleRoots ∅
local notation "PI" => ComplexCharacterParameter F (fam.P I)
local notation "Probe" => CoverCuspidalProbe (fam := fam) hσ rho
local notation "ES" => fun (c : C) lam => eisensteinSeries hK π σ (φ c) lam

set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

/-- Finite weighted sums of regular covering Eisenstein series have entire cuspidal row
values for the polynomial formed from all the competing factors. -/
def CoverWeightedCuspidalValuesStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := hN
  have := hrho
  IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p B₀) K →
  (∀ c, IsCoverAutomorphicFunctionOn hG hcalc π
    (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (j.representedRadicalLift I))
    (K.comap (ofInfinite F G).toMonoidHom) rho (φ c)) →
  (∀ c (n : ℕ) (e : (Fin n → ℂ) →ₗ[ℂ] PI), Differentiable ℂ (fun z => weight c (e z))) →
  ∃ (R : ℝ) (data : ∀ J : Idx, CompetingWeylExponents fam I J 1)
    (m : ∀ J, Fin (data J).size → ℕ) (rhs : Probe → PI → ℂ),
    (∀ z (n : ℕ) (e : (Fin n → ℂ) →ₗ[ℂ] PI), Differentiable ℂ (fun p => rhs z (e p))) ∧
    ∀ lam, (fam.rootPresentation I).IsRegularParameter hA hT R lam → ∀ z,
      coverCuspidalHomogeneousValue hπ hσ rho s j data m z lam (∑ c, weight c lam • ES c lam) = rhs z lam

set_option maxHeartbeats 5500000 in
theorem coverWeightedCuspidalValues : CoverWeightedCuspidalValuesStatement j hπ hσ s hK rho hN hrho hG
    hcalc φ weight := by
  intro hKmax hKmin hφ hWeight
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
  let pol (z : Probe) (lam : PI) := coverCompetingTestPolynomial (d' z.1) (m' z.1) lam z.2.2.1
  let eval (z : Probe) (lam : PI) := aeval (leftTranslationEnd ((s z.1).lift (ofAdd z.2.2.1))) (pol z lam)
  let rhsTerm (z : Probe) (c : C) (lam : PI) := coverLeviTestPairing fam z.1 hπ hσ z.2.1.value
    (coverNestedTestInput (π := π) hK (jJ := j.representedRadicalLift z.1) (φ c) lam)
  let rhs (z : Probe) (lam : PI) := eval z lam (∑ c, weight c lam • rhsTerm z c lam) z.2.2.2
  refine ⟨R, d', m', rhs, ?_, ?_⟩
  · intro z n e
    have hRhs (c : C) (y : E) : Differentiable ℂ (fun p : Fin n → ℂ => rhsTerm z c (e p) y) := by
      simp only [rhsTerm, coverNestedTestInput_pairing_eq hπ hσ (j.isLift_representedRadicalLift z.1) hK]
      split_ifs
      · exact (differentiable_const _).mul (hK.differentiable_heightPower e (π y))
      · exact differentiable_const _
    let B := (∑ i : Fin (d' z.1).size, (m' z.1 i + 1)) + 1
    have hB (p : Fin n → ℂ) : (pol z (e p)).natDegree < B := by
      dsimp only [pol]
      rw [coverCompetingTestPolynomial_natDegree]
      exact Nat.lt_succ_self _
    have he : (fun p : Fin n → ℂ => rhs z (e p)) = fun p => ∑ i ∈ Finset.range B,
        (pol z (e p)).coeff i * (∑ c, weight c (e p) *
          rhsTerm z c (e p) (((s z.1).lift (ofAdd z.2.2.1)) ^ i * z.2.2.2)) := by
      funext p
      change eval z (e p) _ _ = _
      dsimp only [eval]
      rw [aeval_leftTranslationEnd_apply _ _ (hB p)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact Differentiable.fun_sum fun i _ =>
      (coverCompetingTestPolynomial_entire (d' z.1) (m' z.1) e z.2.2.1 i).mul
        (Differentiable.fun_sum fun c _ => (hWeight c n e).mul (hRhs c _))
  · intro lam hreg z
    let J := z.1
    let test := z.2.1
    let rad := fam.iU J ≫ fam.p J
    let ψ := test.value
    let ct (c : C) := coverSubgroupConstantTerm rad (j.representedRadicalLift J) (ES c lam)
    have hTest (c : C) := hEq c J lam
      (ParabolicRootPresentation.IsRegularParameter.mono (fam.rootPresentation I) hA hT (hR2 c J) hreg)
      test.compact test.isMaximal ψ
      test.automorphic test.cuspidal
    have hct (c : C) : Continuous (ES c lam) := (hRc c lam
      (ParabolicRootPresentation.IsRegularParameter.mono (fam.rootPresentation I) hA hT (hR1 c) hreg)).1
    have hRat (c : C) : IsLeftInvariantUnder σ.range (ES c lam) :=
      eisensteinSeries_leftRationalInvariant hK hσ (j.isLift_representedRadicalLift I) (hφ c).1
        (fam.isCompatible I).levi (fam.isUnipotentRadical I) lam
    let hU := fam.isUnipotentRadical J
    let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range rad)) :=
      compactSpace_rationalQuotient_range_unipotent F rad hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
    have hCT : j.constantTerm J (∑ c, weight c lam • ES c lam) = ∑ c, weight c lam • ct c := by
      rw [← j.coverSubgroupConstantTerm_representedRadicalLift]
      funext y
      have heq : (∑ c, weight c lam • ES c lam) = fun x => ∑ c, weight c lam * ES c lam x := by
        funext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq, coverSubgroupConstantTerm_finset_sum]
      · simp only [ct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rad]
      · exact fun c _ => integrable_coverSubgroupConstantTermIntegrand rad
          (j.isLift_representedRadicalLift J) (hRat c) (hct c) y
    have hPair : coverLeviTestPairing fam J hπ hσ ψ (j.constantTerm J (∑ c, weight c lam • ES c lam)) =
        ∑ c, weight c lam • coverLeviTestPairing fam J hπ hσ ψ (ct c) := by
      rw [hCT, coverLeviTestPairing_finsetSum]
      · refine Finset.sum_congr rfl fun c _ => ?_
        funext y
        unfold coverLeviTestPairing
        rw [map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      · intro c _ y
        rw [map_smul]
        exact ((hTest c).1 y).1.smul (weight c lam)
    let trans := leftTranslationEnd ((s J).lift (ofAdd z.2.2.1))
    have hPol : pol z lam = ∏ c : C, coverCompetingTestPolynomial (data c J) (m c J) lam z.2.2.1 :=
      coverCompetingTestPolynomial_concat _ _ _ _
    have hEach (c : C) : eval z lam (coverLeviTestPairing fam J hπ hσ ψ (ct c)) =
        eval z lam (rhsTerm z c lam) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      change aeval trans (pol z lam) (coverLeviTestPairing fam J hπ hσ ψ (ct c) - rhsTerm z c lam) = 0
      rw [hPol, ← Finset.prod_erase_mul _ _ (Finset.mem_univ c), map_mul, Module.End.mul_apply]
      rw [show aeval trans (coverCompetingTestPolynomial (data c J) (m c J) lam z.2.2.1)
        (coverLeviTestPairing fam J hπ hσ ψ (ct c) - rhsTerm z c lam) = 0 from (hTest c).2 z.2.2.1,
        map_zero]
    change eval z lam _ _ = rhs z lam
    rw [hPair]
    simp only [rhs, map_sum, map_smul, hEach]

end Langlands.Covering.CentralCover
