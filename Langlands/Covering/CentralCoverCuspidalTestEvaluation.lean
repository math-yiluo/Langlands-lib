import Langlands.Covering.CentralCoverCompetingBruhatTest
import Langlands.Covering.CentralCoverLeviConstantTermPairing
import Langlands.Global.AdelicStandardConstantTermTwist

/-! Continuous evaluation and the height factor of the covering cuspidal test. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjJ : IsUnipotentLift π σ _ jJ)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.affineU
  StandardParabolicFamily.finiteTypeM StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "aL" => coverPullbackToAmbient π iL
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "QL" => CoverNormOneRationalQuotient liftL
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ
local notation "rad" => (fam.iU J ≫ fam.p J)
local notation "CT" => coverSubgroupConstantTerm rad jJ
local notation "C" => adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)

section Twist

variable {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)

omit [IsTopologicalGroup E] in
include hjJ in
/-- The height power for the containing parabolic passes through the radical average. -/
theorem coverSubgroupConstantTerm_parameterTwist_of_le (hJI : J ≤ I) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    CT (parameterTwist hK π φ lam) = parameterTwist hK π (CT φ) lam := by
  funext e
  unfold coverSubgroupConstantTerm parameterTwist
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let u : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range rad) := Quotient.out x
  change φ (jJ u * e) * hK.heightPower lam (π (jJ u * e)) =
    φ (jJ u * e) * hK.heightPower lam (π e)
  obtain ⟨z, hz⟩ := u.property
  change map F (fam.U J) G rad z = u.val at hz
  rw [map_mul, hjJ.lift, ← hz, fam.heightPower_standardRadical_mul I J hK hJI lam z (π e)]

/-- A norm-one test sees the parameter twist only at the external argument. -/
theorem coverLeviTestPairing_parameterTwist_of_le (hJI : J ≤ I) (ψ : EL → ℂ) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F (fam.P I)) (e : E) :
    pair ψ (parameterTwist hK π φ lam) e = pair ψ φ e * hK.heightPower lam (π e) := by
  unfold coverLeviTestPairing
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let m : coverNormOneSubgroup πL := Quotient.out x
  let m₀ : normOneSubgroup F ML := ⟨πL m.val, m.property⟩
  simp only [coverLeviTestIntegrand, LinearMap.coe_mk, AddHom.coe_mk, coverNormOnePairingIntegrand,
    coverNormOneRationalRestriction, mul_one, coverPullbackRestriction_apply, parameterTwist]
  change φ (aL m.val * e) * hK.heightPower lam (π (aL m.val * e)) * starRingEnd ℂ (ψ m.val) = _
  have hm : π (aL m.val * e) = map F ML G qL m₀.val * π e :=
    (map_mul π _ _).trans (congrArg (· * π e) (coverPullback_commutes π iL m.val))
  rw [hm, fam.heightPower_normOneLevi_mul I J hK hJI lam m₀ (π e), mul_right_comm]

include hjJ in
/-- In a nested test the inducing term factors as a fixed pairing times a single height power. -/
theorem coverNestedTestInput_pairing_eq (ψ : EL → ℂ) (φ : E → ℂ)
    (lam : ComplexCharacterParameter F (fam.P I)) (e : E) :
    pair ψ (coverNestedTestInput (π := π) hK (jJ := jJ) φ lam) e =
      (open Classical in if J ≤ I then pair ψ (CT φ) e * hK.heightPower lam (π e) else 0) := by
  classical
  by_cases h : J ≤ I
  · simp only [coverNestedTestInput, ite_eq_left h,
      coverSubgroupConstantTerm_parameterTwist_of_le hjJ hK h,
      coverLeviTestPairing_parameterTwist_of_le hπ hσ hK h]
  · simp [coverNestedTestInput, h, coverLeviTestPairing]

end Twist

section Evaluation

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (R : ℝ) (L : Subgroup E)

local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L

/-- A cuspidal Levi test of the constant term at any external argument gives a continuous
linear functional on the covering uniform-growth space. -/
def CoverCuspidalTestEvaluationStatement : Prop :=
  have := hjJ
  have := ‹IsTopologicalGroup E›
  0 ≤ R → ∀ H : Subgroup (InfiniteAdelicGroupPoints F ML), CompactIwasawa.IsMaximalCompact H →
  ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J) C πL (σL).range H (rho.restrict qL) ψ →
    IsCoverCuspidal πL σL ψ → ∃ T : E → V →L[ℂ] ℂ, ∀ e f,
      Integrable (integrand ψ e (CT (value f))) μL ∧ T e f = pair ψ (CT (value f)) e

/-- The cuspidal test defines a continuous linear evaluation for every real growth exponent. -/
def CoverCuspidalTestEvaluationAnyExponentStatement : Prop :=
  have := hjJ
  have := ‹IsTopologicalGroup E›
  ∀ H : Subgroup (InfiniteAdelicGroupPoints F ML), CompactIwasawa.IsMaximalCompact H →
  ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J) C πL (σL).range H (rho.restrict qL) ψ →
    IsCoverCuspidal πL σL ψ → ∃ T : E → V →L[ℂ] ℂ, ∀ e f,
      Integrable (integrand ψ e (CT (value f))) μL ∧ T e f = pair ψ (CT (value f)) e

set_option maxHeartbeats 2300000 in
theorem coverCuspidalTestEvaluation_anyExponent : CoverCuspidalTestEvaluationAnyExponentStatement
    hπ hσ hjJ rho hN hrho hsmooth hcalc R L := by
  intro H hH ψ hψ hc
  classical
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  let hU := fam.isUnipotentRadical J
  obtain ⟨famL, lifts, S, hS, hrapid⟩ := coverAutomorphicCuspidalRapidDecay (coverPullback qL hπ)
    liftL (fam.leviSmooth J) C (rho.restrict qL) hM hN
  obtain ⟨jU, hjU, _⟩ := hπ.existsUnique_parabolicUnipotentLift hσ (fam.isCompatible J).parabolic hU
  let : LocallyOfFiniteType (fam.U J).X.hom := (show IsClosedSubgroup rad from fam.closedU J).locallyOfFiniteType
  have hjEq : coverRepresentedRadicalLift (fam.iU J) jU = jJ := by
    have hl := isUnipotentLift_coverRepresentedRadicalLift (fam.iU J) jU hjU
    have he := unipotentLift_eq_of_le hπ rad hU.1.isUnipotent le_rfl hl.lift hjJ.lift
    exact he.trans (MonoidHom.ext fun _ => rfl)
  choose T hT using coverLeviConstantTermPairing_anyExponent hπ hσ (fam.iU J) (fam.l J) jU rho hN hrho
    hsmooth hcalc R L hjU hM hU S hS ψ hψ.2.1.1 hψ.1
    (hrapid H hH ψ hψ (hc.isCuspidalAlong_top (coverPullback qL hπ) liftL famL lifts))
  refine ⟨T, fun e f => ?_⟩
  have h := hT e f
  dsimp only at h
  unfold coverLeviConstantTermPairingIntegrand at h
  rw [hjEq] at h
  exact h

theorem coverCuspidalTestEvaluation : CoverCuspidalTestEvaluationStatement
    hπ hσ hjJ rho hN hrho hsmooth hcalc R L := by
  intro _
  exact coverCuspidalTestEvaluation_anyExponent hπ hσ hjJ rho hN hrho hsmooth hcalc R L

end Evaluation

end Langlands.Covering.CentralCover
