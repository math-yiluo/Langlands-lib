import Langlands.Covering.CentralCoverCuspidalTestEvaluation
import Langlands.Global.AdelicCuspidalTestAlgebra
import Langlands.Global.AdelicTwistedConvolution
import Langlands.Analysis.Meromorphic.PiOperatorAssembly

/-! Analytic scalar equations for the competing covering cuspidal tests. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (data : CompetingWeylExponents fam I J 1) (m : Fin data.size → ℕ)

local notation "PI" => ComplexCharacterParameter F (fam.P I)
local notation "D" => RealCharacterDual F (fam.P J)

/-- The competing translation polynomial has a parameter-independent degree. -/
theorem coverCompetingTestPolynomial_natDegree (lam : PI) (a : D) :
    (coverCompetingTestPolynomial data m lam a).natDegree = ∑ i, (m i + 1) :=
  natDegree_prod_X_sub_C_pow _ _ _

/-- Every coefficient of the competing translation polynomial is entire. -/
theorem coverCompetingTestPolynomial_entire {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] PI) (a : D) :
    IsEntirePolynomialFamily (fun x => coverCompetingTestPolynomial data m (e x) a) := by
  refine IsEntirePolynomialFamily.prod _ fun i _ => (IsEntirePolynomialFamily.X_sub_C ?_).pow _
  let L := ((complexParameterPairing F (fam.P J)).flip a).comp ((data.linear i).comp e)
  change Differentiable ℂ (fun x : Fin n → ℂ => Complex.exp
    (complexParameterPairing F (fam.P J) (data.label i (e x)) a))
  have hL : Differentiable ℂ (fun x => L x) := L.toContinuousLinearMap.differentiable
  have h : Differentiable ℂ (fun x => L x + complexParameterPairing F (fam.P J) (data.offset i) a) :=
    hL.add (differentiable_const _)
  simpa only [CompetingWeylExponents.label, map_add, LinearMap.add_apply, L, LinearMap.comp_apply,
    LinearMap.flip_apply] using h.cexp

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjJ : IsUnipotentLift π σ _ jJ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (R : ℝ) (L : Subgroup E)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift qL hσ
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "CT" => coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ
local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L

/-- The exact scalar residual for a covering cuspidal row, evaluated by the translation polynomial. -/
def coverCuspidalScalarResidual (ψ : EL → ℂ) (φ : E → ℂ) (f : E → ℂ) (lam : PI) (a : D) : E → ℂ :=
  aeval (leftTranslationEnd (s (ofAdd a))) (coverCompetingTestPolynomial data m lam a)
    (pair ψ (CT f) - pair ψ (coverNestedTestInput (π := π) hK (jJ := jJ) φ lam))

set_option maxHeartbeats 1500000 in
/-- The competing cuspidal test gives analytic scalar rows on every open parameter domain. -/
def CoverCuspidalScalarEquationsStatement : Prop :=
  have := hjJ
  have := ‹IsTopologicalGroup E›
  0 ≤ R → ∀ H : Subgroup (InfiniteAdelicGroupPoints F ML), CompactIwasawa.IsMaximalCompact H →
  ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) ψ →
    IsCoverCuspidal πL σL ψ → ∀ (φ : E → ℂ) {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] PI)
      (W : TopologicalSpace.Opens (Fin n → ℂ)),
      ∃ (eqn : (D × E) → W → V →L[ℂ] ℂ) (c : (D × E) → W → ℂ),
        IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn c ∧
        ∀ (p : W) (f : V) (a : D) (y : E), eqn (a, y) p f - c (a, y) p =
          coverCuspidalScalarResidual data m hπ hσ (jJ := jJ) hK s ψ φ (value f) (e p) a y

set_option maxHeartbeats 2700000 in
theorem coverCuspidalScalarEquations : CoverCuspidalScalarEquationsStatement
    data m hπ hσ hjJ hK s rho hN hrho hsmooth hcalc R L := by
  intro hR H hH ψ hψ hc φ n e W
  classical
  obtain ⟨T, hT⟩ := coverCuspidalTestEvaluation hπ hσ hjJ rho hN hrho hsmooth hcalc R L hR H hH ψ hψ hc
  let B := (∑ i : Fin data.size, (m i + 1)) + 1
  let P (a : D) (p : Fin n → ℂ) := coverCompetingTestPolynomial data m (e p) a
  let rhs (p : Fin n → ℂ) := pair ψ (coverNestedTestInput (π := π) hK (jJ := jJ) φ (e p))
  let point (a : D) (y : E) (i : ℕ) := s (ofAdd a) ^ i * y
  let eqn (z : D × E) (p : W) : V →L[ℂ] ℂ :=
    ∑ i ∈ Finset.range B, (P z.1 p).coeff i • T (point z.1 z.2 i)
  let c (z : D × E) (p : W) : ℂ :=
    ∑ i ∈ Finset.range B, (P z.1 p).coeff i * rhs p (point z.1 z.2 i)
  have hVal : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun p : W => p.val) :=
    (contMDiff_subtype_val (U := W) (n := 1)).mdifferentiable one_ne_zero
  have hP (a : D) := coverCompetingTestPolynomial_entire data m e a
  have hRhs (y : E) : Differentiable ℂ (fun p : Fin n → ℂ => rhs p y) := by
    simp only [rhs, coverNestedTestInput_pairing_eq hπ hσ hjJ hK]
    split_ifs
    · exact (differentiable_const _).mul (hK.differentiable_heightPower e (π y))
    · exact differentiable_const _
  refine ⟨eqn, c, ⟨?_, ?_⟩, ?_⟩
  · intro z
    exact isHolomorphicOperatorFamilyOn_sum_smul (Finset.range B) (fun i => T (point z.1 z.2 i))
      (fun i _ => ((hP z.1 i).mdifferentiable.comp hVal).mdifferentiableOn)
  · intro z functional
    have hd : Differentiable ℂ
        (fun p : Fin n → ℂ => ∑ i ∈ Finset.range B, (P z.1 p).coeff i * rhs p (point z.1 z.2 i)) :=
      Differentiable.fun_sum fun i _ => (hP z.1 i).mul (hRhs (point z.1 z.2 i))
    exact ((functional.differentiable.comp hd).mdifferentiable.comp hVal).mdifferentiableOn
  · intro p f a y
    have hB : (P a p.val).natDegree < B := by
      rw [coverCompetingTestPolynomial_natDegree]
      exact Nat.lt_succ_self _
    rw [coverCuspidalScalarResidual, aeval_leftTranslationEnd_apply _ _ hB]
    simp only [eqn, c, sum_apply, smul_apply, smul_eq_mul,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, point, (hT _ _).2]
    rfl

end Langlands.Covering.CentralCover
