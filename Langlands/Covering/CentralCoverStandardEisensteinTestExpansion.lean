import Langlands.Covering.CentralCoverFullBruhatRootExpansion
import Langlands.Covering.CentralCoverFullBruhatTestPolynomial
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints StandardParabolicFamily
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Aubert.General.RationalPointFamily
open Group.RelativeWeylIndexing

universe u v

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (lifts : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (I J : StandardIndex F G fam.i fam.ν)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.affineP
  StandardParabolicFamily.affineU StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F (fam.M J) G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ
local notation "Reg" => (fam.rootPresentation I).IsRegularParameter
  (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Root" => (fam.rootPresentation I).rootFunctional
  (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
local notation "Roots" => (fam.rootPresentation I).unipotentRoots
local notation "X" => ComplexCharacterParameter F (fam.P I)
local notation "Auto" L => IsCoverAutomorphicFunctionOn hsmooth hcalc π
  (parabolicCoverSubgroup σ (fam.iU L) (fam.l L) (lifts.representedRadicalLift L))
  (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "Test" H => IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
  (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
  πL (σL).range H (rho.restrict qL)

omit [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left] in
private theorem pair_smul_eq (ψ : EL → ℂ) (c : ℂ) (f : E → ℂ) (g : E) :
    pair ψ (c • f) g = c * pair ψ f g := by
  change (∫ x, integrand ψ g (c • f) x ∂μL) = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, coverLeviTestPairing]

private theorem exists_unipotentLift_of_sameRange {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {E : Type v} [Group E] [TopologicalSpace E]
    {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    {S T : SubgroupFunctor G} (h : S = T) (j : AdelicSubgroupPoints.adelicPoints F G T →* E)
    (hj : IsUnipotentLift π σ _ j) :
    ∃ j' : AdelicSubgroupPoints.adelicPoints F G S →* E, IsUnipotentLift π σ _ j' := by
  subst T
  exact ⟨j, hj⟩

include hN in
set_option maxHeartbeats 6500000 in
private theorem testedFullPiece
    {I₁ J₁ : Idx} {n : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J₁ n)
    (jS : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)) →* E)
    (jT : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J)) →* E)
    (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)
    (hFull : J₁ = J)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hpos : ∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk n) α ∈
      positiveRelativeRoots fam.i fam.ν) (φ : E → ℂ) (hφ : (Auto I) φ) :
    let S := pc.toConstantTermSummand h₀
    let inner (lam : X) := intertwiningIntegral S.iwasawa π σ S.iU' (S.iV' ≫ S.g' ≫ fam.p J)
      jT S.w (coverSubgroupConstantTerm (S.iU' ≫ S.f ≫ fam.p I) jS φ) (parameterRestrict S.f lam)
    ∃ (k : ℕ) (forms : Fin k → E → ℂ) (slope : X →ₗ[ℂ] ComplexCharacterParameter F (fam.P J))
      (co : Fin k → X → ℂ) (D : Set X),
      IsOpenDenseInCoordinates D ∧ (∀ i, IsMeromorphicInCoordinatesOn (co i) D) ∧
      (∀ i, HasRootHyperplanePoles Root Roots (co i) D) ∧
      ∃ R : ℝ, ∀ lam, Reg R lam →
      ∀ (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL → ℂ, (Test H) ψ → IsCoverCuspidal πL σL ψ → ∀ g : E,
        pair ψ (inner lam) g = ∑ i, co i lam * (pair ψ (forms i) g * (hK J).heightPower (slope lam) (π g)) := by
  subst J₁
  dsimp only
  obtain ⟨k, forms, co, D, hD, hForms, hMer, hPoles, R, hAgree⟩ :=
    coverFullBruhatRootExpansion fam hK h₀ lifts hπ hσ rho hsmooth hcalc pc jS jT hjS hjT hKmax hN hrho
      hpos φ hφ
  let slope := (weylParameter (fam.l I₁) pc.conjugation pc.target.projection).comp
    (parameterRestrict pc.source.inclusion)
  refine ⟨k, forms, slope, co, D, hD, hMer, hPoles, R, fun lam hlam H hH ψ hψ hCusp g => ?_⟩
  let S := pc.toConstantTermSummand h₀
  change pair ψ (intertwiningIntegral S.iwasawa π σ S.iU' (S.iV' ≫ S.g' ≫ fam.p J) jT S.w
    (coverSubgroupConstantTerm (S.iU' ≫ S.f ≫ fam.p I) jS φ) (parameterRestrict pc.source.inclusion lam)) g = _
  rw [hAgree lam hlam, coverLeviTestPairing_parameterTwist_of_le hπ hσ (hK J) le_rfl]
  let terms (i : Fin k) := co i lam • forms i
  have hInt (i : Fin k) (e : E) : Integrable (integrand ψ e (forms i)) μL :=
    coverLeviTestIntegrand_integrable_of_moderateGrowth hπ hσ rho hN (forms i) (hForms i).2.1.1
      (fun a ha => (hForms i).1 _ (rationalLift_mem_parabolicCoverSubgroup
        (lifts.isLift_representedRadicalLift J) (fam.isCompatible J).levi (fam.isUnipotentRadical J) a ha))
      (hForms i).2.2.2.2 hH ψ hψ hCusp e
  have hInt' (i : Fin k) (e : E) : Integrable (integrand ψ e (terms i)) μL := by
    rw [show terms i = co i lam • forms i from rfl, map_smul]
    exact (hInt i e).const_mul (co i lam)
  have hSum : (fun x => ∑ i, co i lam * forms i x) = ∑ i, terms i := by
    funext x
    simp only [Finset.sum_apply, terms, Pi.smul_apply, smul_eq_mul]
  rw [hSum, coverLeviTestPairing_finsetSum hπ hσ _ terms ψ fun i _ => hInt' i]
  simp only [Finset.sum_apply, Finset.sum_mul, terms, pair_smul_eq, mul_assoc]
  rfl

/-- Every standard norm-one cuspidal test of the regular covering Eisenstein
series is a sum of continued intertwining coefficients, fixed test pairings
and entire height factors. -/
def CoverStandardEisensteinTestExpansionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hN
  have := h₀
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ φ : E → ℂ, (Auto I) φ →
    ∃ (k : ℕ) (forms : Fin k → E → ℂ)
      (slope : Fin k → X →ₗ[ℂ] ComplexCharacterParameter F (fam.P J))
      (co : Fin k → X → ℂ) (D : Set X),
      IsOpenDenseInCoordinates D ∧ (∀ i, IsMeromorphicInCoordinatesOn (co i) D) ∧
      (∀ i, HasRootHyperplanePoles Root Roots (co i) D) ∧
      ∃ R : ℝ, ∀ lam, Reg R lam →
      ∀ (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL → ℂ, (Test H) ψ → IsCoverCuspidal πL σL ψ → ∀ g : E,
        pair ψ (lifts.constantTerm J (eisensteinSeries (hK I) π σ φ lam)) g =
          ∑ i, co i lam * (pair ψ (forms i) g * (hK J).heightPower (slope i lam) (π g))

set_option maxHeartbeats 14000000 in
theorem coverStandardEisensteinTestExpansion :
    CoverStandardEisensteinTestExpansionStatement fam hK h₀ lifts hπ hσ rho hN hsmooth hcalc I J := by
  intro hKmax hrho φ hφ
  classical
  obtain ⟨-, -, CM, cs, hcs⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  let PI := fam.simpleRootsOfIndex I
  let PJ := fam.simpleRootsOfIndex J
  have hPI : rootSet fam.i fam.ν PI = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hPJ : rootSet fam.i fam.ν PJ = J.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
  obtain ⟨rep, hRep, -, hReps⟩ := fam.exists_standardBruhatRepresentatives cs PI PJ I J 1 hcs hPI hPJ
  let Wm := {v : relativeWeylGroup fam.i // IsMinimal cs PJ PI v}
  have hRep' (w : Wm) : (QuotientGroup.mk (rep w) : relativeWeylGroup fam.i) = w.val := hRep w
  let source (w : Wm) := fam.indexOfSimpleRoots (intersectionSubset cs PJ PI w.val)
  let target (w : Wm) := fam.indexOfSimpleRoots (intersectionSubset cs PI PJ w.val⁻¹)
  have hPiece (w : Wm) : Nonempty (StandardBruhatPiece fam I J (source w) (target w) (rep w)) := by
    have hmin : IsMinimal cs PJ PI (QuotientGroup.mk (rep w) : relativeWeylGroup fam.i) := by
      rw [hRep' w]
      exact w.property
    have h := fam.standardBruhatPiece (rep w) cs PI PJ hcs hmin
    rw [fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_simpleRootsOfIndex J, hRep' w] at h
    exact h
  let pc (w : Wm) := (hPiece w).some
  have hPos (w : Wm) (α) (hα : α ∈ I.val) :
      schemeWeylCharacterAction fam.i (QuotientGroup.mk (rep w)) α ∈ positiveRelativeRoots fam.i fam.ν := by
    rw [hRep' w]
    have hα' : α ∈ rootSet fam.i fam.ν PI := hPI.symm ▸ hα
    obtain ⟨a, ha, rfl⟩ := hα'
    have hlen := ((minimalityLengthCriterion_proof cs PJ PI _).mp w.property).2 a ha
    exact (hcs.2.2.1 _ a).mp hlen
  choose jS hjS using fun w : Wm => exists_unipotentLift_of_sameRange
    (congrArg SubgroupFunctor.range (show fam.iU (source w) ≫ (pc w).source.inclusion ≫ fam.p I =
      fam.iU (source w) ≫ fam.p (source w) by rw [(pc w).source.inclusion_comp]))
    (lifts.representedRadicalLift (source w)) (lifts.isLift_representedRadicalLift (source w))
  choose jT hjT using fun w : Wm => exists_unipotentLift_of_sameRange
    (congrArg SubgroupFunctor.range (show fam.iU (target w) ≫ (pc w).target.inclusion ≫ fam.p J =
      fam.iU (target w) ≫ fam.p (target w) by rw [(pc w).target.inclusion_comp]))
    (lifts.representedRadicalLift (target w)) (lifts.isLift_representedRadicalLift (target w))
  let Full := {w : Wm // target w = J}
  choose k forms slope co D hD hMer hPoles R hR using fun w : Full =>
    testedFullPiece fam hK h₀ lifts hπ hσ rho hN hsmooth hcalc I J (pc w.val)
      (jS w.val) (jT w.val) (hjS w.val) (hjT w.val) w.property hKmax hrho (hPos w.val) φ hφ
  obtain ⟨R₀, hR₀⟩ := coverStandardBruhatTestExpansion hπ hσ rho hN h₀ pc
    (lifts.isLift_representedRadicalLift I) (lifts.isLift_representedRadicalLift J) jS jT hjS hjT hrho φ
    hReps hφ.2.1.1 hφ.1 hφ.2.2.2.2
  let T := ⋂ w, D w
  have hT : IsOpenDenseInCoordinates T := isOpenDenseInCoordinates_iInter_of_finite hD
  let bound := ∑ w : Full, |R w|
  have hBound (w : Full) : R w ≤ bound := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun z => |R z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  let e := Fintype.equivFin (Σ w : Full, Fin (k w))
  refine ⟨_, fun i => forms (e.symm i).1 (e.symm i).2, fun i => slope (e.symm i).1,
    fun i => co (e.symm i).1 (e.symm i).2, T, hT,
    fun i => (hMer _ _).mono' hT (iInter_subset D (e.symm i).1),
    fun i => (hPoles _ _).mono (iInter_subset D (e.symm i).1),
    max R₀ bound, fun lam hlam H hH ψ hψ hCusp g => ?_⟩
  obtain ⟨hFull, hTests⟩ := hR₀ lam
    (fun α hα => (le_max_left R₀ bound).trans_lt (hlam α hα))
  obtain ⟨-, hZero, -, hSum⟩ := hTests H hH ψ hψ hCusp g
  let S (w : Wm) := (pc w).toConstantTermSummand h₀
  let series (w : Wm) := (S w).coverTerm π σ (jS w) (jT w) φ lam
  rw [← lifts.coverSubgroupConstantTerm_representedRadicalLift]
  have hSum' : pair ψ (coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) (lifts.representedRadicalLift J)
      (eisensteinSeries (hK I) π σ φ lam)) g = ∑ w, pair ψ (series w) g := hSum
  rw [hSum', ← Fintype.sum_subtype_add_sum_subtype (fun w : Wm => target w = J) (fun w => pair ψ (series w) g)]
  have hProper : ∑ w : {z : Wm // ¬ target z = J}, pair ψ (series w.val) g = 0 :=
    Finset.sum_eq_zero fun w _ => hZero w.val w.property
  have hReindex :
      (∑ i, co (e.symm i).1 (e.symm i).2 lam *
        (pair ψ (forms (e.symm i).1 (e.symm i).2) g * (hK J).heightPower (slope (e.symm i).1 lam) (π g))) =
        ∑ x : Σ w : Full, Fin (k w), co x.1 x.2 lam *
          (pair ψ (forms x.1 x.2) g * (hK J).heightPower (slope x.1 lam) (π g)) :=
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  rw [hProper, add_zero, hReindex, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hPieceEq : series w.val =
      intertwiningIntegral (S w.val).iwasawa π σ (S w.val).iU' ((S w.val).iV' ≫ (S w.val).g' ≫ fam.p J)
        (jT w.val) (S w.val).w (coverSubgroupConstantTerm ((S w.val).iU' ≫ (S w.val).f ≫ fam.p I)
          (jS w.val) φ) (parameterRestrict (S w.val).f lam) := hFull w.val w.property
  rw [hPieceEq]
  exact hR w lam (fun α hα => ((hBound w).trans (le_max_right R₀ bound)).trans_lt (hlam α hα)) H hH ψ hψ hCusp g

end Langlands.Covering.CentralCover
