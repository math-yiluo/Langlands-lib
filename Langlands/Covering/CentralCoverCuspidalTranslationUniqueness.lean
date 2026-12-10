import Langlands.Covering.CentralCoverLeadingConstantTermInjectivity
import Langlands.Covering.CentralCoverCompetingBruhatTest
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinRootHyperplaneCompactReduction
import Langlands.Global.IntertwiningDifference.GoodCompact

/-! Uniqueness for the homogeneous cuspidal translation equations at regular parameters. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {I : StandardIndex F G fam.i fam.ν}
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q)
  (data : ∀ Q : StandardIndex F G fam.i fam.ν, CompetingWeylExponents fam I Q 1)
  (m : ∀ Q, Fin (data Q).size → ℕ)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "D[" J "]" => RealCharacterDual F (fam.P J)
local notation "PI" => ComplexCharacterParameter F (fam.P I)
local notation "ML[" J "]" => fam.M J
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML[J] G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift (π := π) qL[J] hσ
local notation "liftL[" J "]" => isRationalLift_coverPullback qL[J] hσ
local notation "νL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) liftL[J]
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) : Idx)

/-- The homogeneous cuspidal equations require integrability of each test and
annihilation of the tested constant term by the competing translation factors. -/
def HasCoverCuspidalTranslationEquations (lam : PI) (f : E → ℂ) : Prop :=
  ∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F ML[J])), CompactIwasawa.IsMaximalCompact H →
  ∀ ψ : EL[J] → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F ML[J] (fam.leviSmooth J)) πL[J] (σL[J]).range H
    (rho.restrict qL[J]) ψ → IsCoverCuspidal πL[J] σL[J] ψ →
    (∀ y : E, Integrable (coverLeviTestIntegrand fam J hσ ψ y (j.constantTerm J f)) νL[J]) ∧
    ∀ a : D[J], aeval (leftTranslationEnd ((s J).lift (ofAdd a))) (coverCompetingTestPolynomial
      (data J) (m J) lam a) (coverLeviTestPairing fam J hπ hσ ψ (j.constantTerm J f)) = 0

variable [Fintype (relativeWeylGroup fam.i)] [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hG)

set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

/-- At sufficiently regular parameters, the homogeneous cuspidal translation
equations have zero automorphic kernel. -/
def CoverCuspidalTranslationUniquenessStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  ∃ R : ℝ, ∀ lam : PI, (fam.rootPresentation I).IsRegularParameter hA hT R lam →
    0 < N → IsClosedSubgroup rho → ∀ {K : Subgroup (AdelicGroupPoints F G)},
      IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p B₀) K → ∀ f : E → ℂ,
      IsCoverAutomorphicFunctionOn hG hcalc π σ.range (K.comap (ofInfinite F G).toMonoidHom) rho f →
      HasCoverCuspidalTranslationEquations j hπ hσ s data m rho lam f → f = 0

set_option maxHeartbeats 3200000 in
theorem coverCuspidalTranslationUniqueness : CoverCuspidalTranslationUniquenessStatement j hπ hσ s data m
    rho hG hcalc := by
  have : Finite Idx := fam.finite_standardIndex
  let shift (z : Sigma fun J : Idx => Fin (data J).size) :=
    fam.chamberEmbedding z.1 (parameterRealPart F (fam.P z.1) ((data z.1).offset z.2))
  obtain ⟨R, hR⟩ := fam.exists_regular_forall_not_isLeadingExponent I (Set.range shift) (Set.finite_range shift)
  refine ⟨R, fun lam hreg hN hrho K hKmax hKmin f hf hEq => ?_⟩
  have hNonleading (J : Idx) (i : Fin (data J).size) : ¬ fam.IsLeadingExponent J ((data J).label i lam) :=
    hR lam hreg _ ((data J).competing i) ((data J).positive i) J _ _ ⟨⟨J, i⟩, rfl⟩
      (CompetingWeylExponents.chamberEmbedding_label fam (data J) i lam)
  have hKi : CompactIwasawa.IsMaximalCompact (K.comap (ofInfinite F G).toMonoidHom) := by
    rw [hKmax.comap_ofInfinite_eq_map_infinite]
    exact hKmax.isMaximalCompact_map_infinite
  apply j.coverLeadingConstantTermInjectivity hπ hσ hG hcalc rho s f hN hKmin _ hKi hf
  intro J hlow
  have hKJ := hKmin.of_range_le ((fam.le_iff_range_le B₀ J).mp (empty_subset _))
  obtain ⟨S, parts, hsum, hParts⟩ := coverCuspidalConstantTermSupport fam J hπ hσ j hKJ rho hN hG hcalc
    (s J).lift Finset.univ (fun i => (data J).label i lam) (m J) hKmax hrho (s J).continuous_lift
    (s J).lift_mem f hf hlow (hEq J)
  refine ⟨S, parts, hsum, fun mu hm => ⟨(hParts mu hm).1, fun hne => ?_⟩⟩
  obtain ⟨i, _, rfl⟩ := (hParts mu hm).2 hne
  exact hNonleading J i

end Langlands.Covering.CentralCover
