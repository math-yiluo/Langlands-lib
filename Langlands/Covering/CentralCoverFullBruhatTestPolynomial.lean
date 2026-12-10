import Langlands.Covering.CentralCoverFullBruhatExponents
import Langlands.Covering.CentralCoverLeviTestExponent
import Langlands.Covering.CentralCoverSplitExponentPolynomial

/-! Translation equations for the norm-one Levi tests of full-target Bruhat pieces. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Global.StandardParabolicFamily
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint AdelicDifferentialCommutator)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I I₁ J : StandardIndex F G fam.i fam.ν}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "D" => RealCharacterDual F (fam.P J)
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ

/-- The norm-one test commutes with finite sums of integrable test integrands. -/
theorem coverLeviTestPairing_finsetSum {Idx : Type*} (S : Finset Idx) (T : Idx → E → ℂ)
    (ψ : EL → ℂ) (hInt : ∀ i ∈ S, ∀ e, Integrable (integrand ψ e (T i)) μL) :
    pair ψ (∑ i ∈ S, T i) = ∑ i ∈ S, pair ψ (T i) := by
  funext e
  change (∫ x, integrand ψ e (∑ i ∈ S, T i) x ∂μL) = _
  simp_rw [map_sum, Finset.sum_apply]
  exact integral_finsetSum S (fun i hi => hInt i hi e)

variable {w : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J w)

/-- The linear spectral term of the unnormalized exponent of the full-target piece. -/
def fullBruhatSlope : ComplexCharacterParameter F (fam.P I) →ₗ[ℂ]
    ComplexCharacterParameter F (fam.P J) :=
  (weylParameter (fam.l I₁) pc.conjugation pc.target.projection).comp
    (parameterRestrict pc.source.inclusion)

/-- The constant spectral term of the unnormalized exponent of the full-target piece. -/
def fullBruhatOffset (ν : ComplexCharacterParameter F (fam.P I₁)) :
    ComplexCharacterParameter F (fam.P J) :=
  halfModulusParameter F (fam.P J) + weylParameter (fam.l I₁) pc.conjugation pc.target.projection
    (ν - halfModulusParameter F (fam.P I₁))

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable [IsClosedImmersion (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left]
  [IsClosedImmersion (fam.iU J ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left]
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  (hjI : IsUnipotentLift π σ _ jI)
  {jS : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)) →* E}
  {jT : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)) →* E}
  (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)
  (s₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "u′" => (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)
local notation "v′" => (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)
local notation "Inner" => intertwiningIntegrand hK π σ (fam.iU I₁) v′ jT w.val
local notation "Pint" => intertwiningIntegral hK π σ (fam.iU I₁) v′ jT w.val
local notation "μ" => intertwiningMeasure F (pc.source.inclusion ≫ fam.p I) (fam.iU I₁) v′
  (innerAdelicPoint F G w.val)

set_option maxHeartbeats 1500000 in
/-- A single finite list of affine exponents and multiplicities works for the
Levi tests of each convergent full-target Bruhat integral. -/
def CoverFullBruhatTestPolynomialStatement : Prop :=
  have := hjI
  have := hjS
  have := hjT
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    (∀ a : Multiplicative D, s₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a : Multiplicative D, characterLog F (fam.P J) (s₀ a) = a.toAdd) →
    (∀ a : Multiplicative D, π (s a) = map F (fam.P J) G (fam.p J) (s₀ a)) →
    ∀ φ : E → ℂ,
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ (S : Finset (ComplexCharacterParameter F (fam.P I₁))) (k : ℕ),
        ∀ lam : ComplexCharacterParameter F (fam.P I),
          let f := coverSubgroupConstantTerm u′ jS φ
          let lam₁ := parameterRestrict pc.source.inclusion lam
          (∀ e, Integrable (Inner f lam₁ e) μ) →
          ∀ ψ : EL → ℂ, (∀ e, Integrable (integrand ψ e (Pint f lam₁)) μL) →
          ∀ a : D, aeval (leftTranslationEnd (s (ofAdd a)))
            (∏ ν ∈ S, (X - C (Complex.exp (complexParameterPairing F (fam.P J)
              (fullBruhatOffset pc ν + fullBruhatSlope pc lam) a))) ^ (k + 1))
            (pair ψ (Pint f lam₁)) = 0

set_option maxHeartbeats 2000000 in
theorem coverFullBruhatTestPolynomial :
    CoverFullBruhatTestPolynomialStatement hπ hσ pc hK hjI hjS hjT s₀ s rho hsmooth hcalc := by
  intro hKmax hrho hmem hlog hproj φ hφ
  obtain ⟨S, k, hk⟩ :=
    coverFullBruhatExponentsOfDegree pc hK hπ hσ hjI hjS hjT s₀ s rho hsmooth hcalc
      hKmax hrho hmem hlog hproj φ hφ
  refine ⟨S, k, ?_⟩
  intro lam f lam₁ hInner ψ hInt a
  obtain ⟨T, hsum, hT⟩ := hk lam hInner
  have hIntT ν (hν : ν ∈ S) (e : E) :=
    integrable_coverLeviTest_of_mem_splitTranslateSpan fam J hπ hσ ψ hInt (hT ν hν).1 e
  have hPair := coverLeviTestPairing_finsetSum hπ hσ S T ψ hIntT
  rw [hsum, hPair]
  apply Langlands.Global.aeval_prod_sum_eq_zero
  intro ν hν
  apply coverSplitExponentPolynomial
  apply coverLeviTestExponent fam J hπ hσ s (fun b => ⟨s₀ b, hmem b, (hproj b).symm⟩)
    ψ (T ν) _ k (hIntT ν hν)
  rw [fullBruhatOffset, fullBruhatSlope, LinearMap.comp_apply, add_assoc, ← map_add,
    sub_add_eq_add_sub, add_sub_assoc]
  exact (hT ν hν).2

end Langlands.Covering.CentralCover
