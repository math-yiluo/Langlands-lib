import Langlands.Shimura.PEL.HarrisCMMatsushimaBettiReduction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterOccurrence

/-! # The automorphic comparison needed for the Harris CM occurrence -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

variable {Z : Type} [Group Z] (z : Z →* D.archimedeanCentralizer C)
  (hz : ∀ a k, Commute (z a) k) (had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x)
  {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

local notation "Kf(" U ")" => (inverseOpposite (U).obj).subgroup
local notation "BettiRep(" I "," i ")" =>
  (towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
    (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation
local notation "Rel(" U "," χ "," i ")" => D.automorphicCharacterLevelCohomology C z χ hz had
  (Kf(U)) ρ i

/-- The Hecke Hom space from the fixed-character relative cohomology to the Betti tower. -/
abbrev cmHarrisAutomorphicBettiComparisonHom [Algebra K ℂ]
    (U : SmallCMLevel D) (I : Type) (i : ℕ) (χ : Z →* ℂˣ) :=
  letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had (Kf(U)) ρ i
  Rel(U, χ, i) →ₗ[LevelHeckeAlgebra ℂ (Kf(U))] fixedVectors (BettiRep(I, i)) (Kf(U))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Hecke-linear injection of the matching relative cohomology into Betti cohomology
transfers the specified automorphic occurrence. -/
theorem cmHarrisComplexBettiOccurrence_of_automorphicComparison (j : K →+* ℂ)
    (U : SmallCMLevel D) (I : Type) (i : ℕ)
    (hfix : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ Kf(U), πf g v = v)
    (hcoh : D.IsCohomologicalAutomorphicFinitePart C j πf ρ i)
    (hcomp : ∀ χ : Z →* ℂˣ, D.automorphicCharacterLevelHasInvariantComplements C z hz had (Kf(U)) χ)
    (hcompare : letI : Algebra K ℂ := j.toAlgebra
      ∀ χ : Z →* ℂˣ,
        ∃ f : cmHarrisAutomorphicBettiComparisonHom D C ρ z hz had U I i χ,
          Function.Injective f) :
    letI : Algebra K ℂ := j.toAlgebra
    Nontrivial (cmHarrisComplexBettiTowerHeckeMultiplicity D C ρ πf I i U) := by
  let : Algebra K ℂ := j.toAlgebra
  obtain ⟨χ, hχ⟩ :=
    D.exists_nontrivial_automorphicCharacterHeckeMultiplicity_of_invariantComplements C
      z hz had (Kf(U)) πf ρ j i hfix hcoh hcomp
  letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had (Kf(U)) ρ i
  obtain ⟨f, hf⟩ := hcompare χ
  letI : Nontrivial (fixedVectors (baseChangeRepresentation ℂ πf) (Kf(U)) →ₗ[
    LevelHeckeAlgebra ℂ (Kf(U))] Rel(U, χ, i)) := hχ
  obtain ⟨m, hm⟩ := exists_ne (0 : fixedVectors (baseChangeRepresentation ℂ πf) (Kf(U)) →ₗ[
    LevelHeckeAlgebra ℂ (Kf(U))] Rel(U, χ, i))
  refine ⟨f.comp m, 0, fun h => hm ?_⟩
  apply LinearMap.ext
  intro v
  apply hf
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using LinearMap.congr_fun h v

set_option hygiene false in
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Matsushima injection and transporter-natural coefficient comparison
give the middle-degree occurrence for the stated admissible finite representation. -/
theorem cmHarrisMiddleDegreeOccurs_of_automorphicComparison
    (j : K →+* ℂ) (U : SmallCMLevel D) (u : uniformization) (hdiv : D.IsDivision)
    (hπ : Langlands.IsAdmissible πf) (hfix : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ Kf(U), πf g v = v)
    (hcoh : D.IsCohomologicalAutomorphicFinitePart C j πf ρ r)
    (hcomp : ∀ χ : Z →* ℂˣ, D.automorphicCharacterLevelHasInvariantComplements C z hz had (Kf(U)) χ)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid)
    (hcompare : letI : Algebra K ℂ := j.toAlgebra
      TowerFixedVectorComparison (cmHarrisBettiComponentLevelCohomology D C ρ u.index r ⋙
        trivialModuleAction K) →
        ∀ χ : Z →* ℂˣ,
          ∃ f : cmHarrisAutomorphicBettiComparisonHom D C ρ z hz had U u.index r χ,
            Function.Injective f) :
    CMHarrisMiddleDegreeOccurs.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid ρ πf U :=
  cmHarrisMiddleDegreeOccurs_of_complexBettiOccurrence D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid ρ πf j U u hdiv hπ hnat
    (fun h => cmHarrisComplexBettiOccurrence_of_automorphicComparison D C ρ z hz had πf j U
      u.index r hfix hcoh hcomp (hcompare h))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
