import Langlands.Covering.CentralCoverCuspidalScalarEquations
import Langlands.Covering.CentralCoverCuspidalTranslationUniqueness
import Mathlib.Logic.Small.Basic

/-! Simultaneous homogeneous cuspidal rows and their index size. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "D[" J "]" => RealCharacterDual F (fam.P J)
local notation "ML[" J "]" => fam.M J
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML[J] G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift (π := π) qL[J] hσ
local notation "liftL[" J "]" => isRationalLift_coverPullback qL[J] hσ
local notation "νL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) liftL[J]

/-- An intrinsic cuspidal test on the covering Levi with its archimedean compact. -/
structure CoverCuspidalLeviTest (J : Idx) where
  compact : Subgroup (InfiniteAdelicGroupPoints F ML[J])
  isMaximal : CompactIwasawa.IsMaximalCompact compact
  value : EL[J] → ℂ
  automorphic : IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F ML[J] (fam.leviSmooth J)) πL[J] (σL[J]).range compact
    (rho.restrict qL[J]) value
  cuspidal : IsCoverCuspidal πL[J] σL[J] value

/-- A test of a standard constant term, a split logarithm and an evaluation point. -/
abbrev CoverCuspidalProbe := Σ J : Idx, CoverCuspidalLeviTest (fam := fam) hσ rho J × D[J] × E

variable (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q)

omit [IsTopologicalGroup E] in
include hπ s in
/-- All cuspidal probes can be indexed in the universe of the covering group. -/
theorem small_coverCuspidalProbe : Small.{v} (CoverCuspidalProbe (fam := fam) hσ rho) := by
  have : Small.{v} Idx := by
    have : Finite Idx := fam.finite_standardIndex
    let := Fintype.ofFinite Idx
    exact small_of_injective.{v} (Fintype.equivFin (α := Idx)).injective
  have : Small.{v} (AdelicGroupPoints F G) := small_of_surjective.{v} hπ.surjective
  have hclosed (J : Idx) : IsClosedImmersion (qL[J]).hom.hom.left :=
    ((fam.isCompatible J).levi.isClosedSubgroup.comp (fam.isCompatible J).parabolic.isClosedSubgroup)
  have hinj (J : Idx) : Function.Injective (iL[J]) := by
    have := hclosed J
    exact (AdelicGroupPoints.isClosedEmbedding_map F ML[J] G qL[J]).injective
  have hD (J : Idx) : Small.{v} D[J] := by
    apply small_of_injective.{v} (f := fun a : D[J] => (s J).lift (ofAdd a))
    intro a b hab
    apply ofAdd.injective
    apply (s J).base_map_injective
    simpa only [(s J).projects] using congrArg π hab
  have hEL (J : Idx) : Small.{v} EL[J] := by
    apply small_of_injective.{v} (f := coverPullbackToAmbient π iL[J])
    intro x y he
    apply Subtype.ext
    apply Prod.ext he
    exact hinj J ((coverPullback_commutes π iL[J] x).symm.trans
      ((congrArg π he).trans (coverPullback_commutes π iL[J] y)))
  have hKi (J : Idx) : Small.{v} (InfiniteAdelicGroupPoints F ML[J]) := by
    apply small_of_injective.{v} (f := fun x => iL[J] (ofInfinite F ML[J] x))
    intro x y he
    have h := congrArg (infinite F ML[J]) (hinj J he)
    simpa only [infinite_ofInfinite] using h
  have hTest (J : Idx) : Small.{v} (CoverCuspidalLeviTest (fam := fam) hσ rho J) := by
    have : Small.{v} (InfiniteAdelicGroupPoints F ML[J]) := hKi J
    have : Small.{v} (Subgroup (InfiniteAdelicGroupPoints F ML[J])) :=
      small_of_injective.{v} (f := fun H : Subgroup (InfiniteAdelicGroupPoints F ML[J]) =>
        (H : Set (InfiniteAdelicGroupPoints F ML[J]))) SetLike.coe_injective
    have : Small.{v} EL[J] := hEL J
    have : Small.{v} (EL[J] → ℂ) := small_Pi (fun _ : EL[J] => ℂ)
    apply small_of_injective.{v} (f := fun t : CoverCuspidalLeviTest (fam := fam) hσ rho J =>
      (t.compact, t.value))
    intro x y he
    cases x
    cases y
    cases Prod.mk.inj he with
    | intro hK hval => cases hK; cases hval; rfl
  infer_instance

variable (j : CoverStandardRadicalLifts fam π σ) {I : StandardIndex F G fam.i fam.ν}
  (data : ∀ Q : StandardIndex F G fam.i fam.ν, CompetingWeylExponents fam I Q 1)
  (m : ∀ Q, Fin (data Q).size → ℕ)
  {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hG)
  (hN : 0 < N) (hrho : IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "V" => UniformGrowthFrechetSpace hG hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hG hcalc rho π σ hN hrho R L
local notation "Probe" => CoverCuspidalProbe (fam := fam) hσ rho
local notation "PI" => ComplexCharacterParameter F (fam.P I)

/-- Value of the homogeneous cuspidal row determined by a probe. -/
def coverCuspidalHomogeneousValue (z : Probe) (lam : PI) (f : E → ℂ) : ℂ :=
  aeval (leftTranslationEnd ((s z.1).lift (ofAdd z.2.2.1)))
    (coverCompetingTestPolynomial (data z.1) (m z.1) lam z.2.2.1)
    (coverLeviTestPairing fam z.1 hπ hσ z.2.1.value (j.constantTerm z.1 f)) z.2.2.2

/-- On a covering uniform-growth space, all homogeneous cuspidal probes give
analytic scalar equations. The tested integrals exist on the full space. -/
def CoverCuspidalHomogeneousRowsStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  0 ≤ R → ∀ {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] PI) (W : TopologicalSpace.Opens (Fin n → ℂ)),
  ∃ (Ix : Type v) (ix : Ix ≃ Probe) (eqn : Ix → W → V →L[ℂ] ℂ),
    IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn (fun _ _ => 0) ∧
    (∀ i p f, eqn i p f = coverCuspidalHomogeneousValue hπ hσ rho s j data m (ix i) (e p) (value f)) ∧
    ∀ (J : Idx) (test : CoverCuspidalLeviTest (fam := fam) hσ rho J) (y : E) (f : V),
      Integrable (coverLeviTestIntegrand fam J hσ test.value y (j.constantTerm J (value f))) νL[J]

set_option maxHeartbeats 3200000 in
theorem coverCuspidalHomogeneousRows : CoverCuspidalHomogeneousRowsStatement hπ hσ rho s j data m hG hcalc
    hN hrho R L := by
  intro hR n e W
  let : Small.{v} Probe := small_coverCuspidalProbe hπ hσ rho s
  let ix := (equivShrink Probe).symm
  have heval (J : Idx) (test : CoverCuspidalLeviTest (fam := fam) hσ rho J) :=
    coverCuspidalTestEvaluation hπ hσ (j.isLift_representedRadicalLift J) rho hN hrho hG hcalc R L hR
      test.compact test.isMaximal test.value test.automorphic test.cuspidal
  choose T hT using heval
  let B (J : Idx) := (∑ i : Fin (data J).size, (m J i + 1)) + 1
  let P (z : Probe) (p : Fin n → ℂ) := coverCompetingTestPolynomial (data z.1) (m z.1) (e p) z.2.2.1
  let point (z : Probe) (i : ℕ) := (s z.1).lift (ofAdd z.2.2.1) ^ i * z.2.2.2
  let row (z : Probe) (p : W) : V →L[ℂ] ℂ :=
    ∑ i ∈ Finset.range (B z.1), (P z p).coeff i • T z.1 z.2.1 (point z i)
  have hVal : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun p : W => p.val) :=
    (contMDiff_subtype_val (U := W) (n := 1)).mdifferentiable one_ne_zero
  refine ⟨_, ix, fun i => row (ix i), ⟨?_, fun _ _ => mdifferentiableOn_const⟩, ?_, ?_⟩
  · intro i
    let z := ix i
    exact isHolomorphicOperatorFamilyOn_sum_smul (Finset.range (B z.1)) (fun k => T z.1 z.2.1 (point z k))
      (fun k _ => ((coverCompetingTestPolynomial_entire (data z.1) (m z.1) e z.2.2.1 k).mdifferentiable.comp
        hVal).mdifferentiableOn)
  · intro i p f
    let z := ix i
    have hB : (P z p.val).natDegree < B z.1 := by
      dsimp only [P]
      rw [coverCompetingTestPolynomial_natDegree]
      exact Nat.lt_succ_self _
    change row z p f = coverCuspidalHomogeneousValue hπ hσ rho s j data m z (e p) (value f)
    rw [coverCuspidalHomogeneousValue, aeval_leftTranslationEnd_apply _ _ hB]
    simp only [row, sum_apply, smul_apply, smul_eq_mul, ←
      j.coverSubgroupConstantTerm_representedRadicalLift, (hT _ _ _ _).2, point, P]
  · intro J test y f
    rw [← j.coverSubgroupConstantTerm_representedRadicalLift]
    exact (hT J test y f).1

end Langlands.Covering.CentralCover
