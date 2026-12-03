import Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement
import Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityStatement
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckeScalarComparison
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelHeckeSelfExtension

/-! # The passage from Betti Hecke occurrence to λ-adic Hecke occurrence -/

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

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- Level elements act trivially on every component of the Betti level presheaf. -/
theorem isLevelTrivial_cmHarrisBettiComponentLevelCohomology (I : Type) (i : ℕ) :
    IsLevelTrivial (cmHarrisBettiComponentLevelCohomology D C ρ I i) := by
  intro U g hg
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext b
  change ((cmHarrisBettiLevelCohomology D C ρ i).map
    (restrictedSelfArrow D.rationalInvolution.LevelSufficientlySmall U g hg).op).hom (x b) = x b
  rw [isLevelTrivial_cmHarrisBettiLevelCohomology D C ρ i U g hg]
  rfl

variable [Algebra K ℂ]

/-- The level presheaf for complexified Betti cohomology, with the trivial commuting action. -/
abbrev cmHarrisComplexBettiLevelCohomology (I : Type) (i : ℕ) :=
  (cmHarrisBettiComponentLevelCohomology D C ρ I i ⋙
    extensionUsingAlgebra (inferInstance : Algebra K ℂ)) ⋙ trivialModuleAction ℂ

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The complexified Betti presheaf is level-trivial. -/
theorem isLevelTrivial_cmHarrisComplexBettiLevelCohomology (I : Type) (i : ℕ) :
    IsLevelTrivial (cmHarrisComplexBettiLevelCohomology D C ρ I i) :=
  isLevelTrivial_trivialModuleAction _ (isLevelTrivial_extension _
    (isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ I i))

variable {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

/-- Hecke multiplicity of the complexified finite representation in the complexified Betti tower. -/
abbrev cmHarrisComplexBettiTowerHeckeMultiplicity (I : Type) (i : ℕ) (U : SmallCMLevel D) :=
  fixedVectors (baseChangeRepresentation ℂ πf) (inverseOpposite U.obj).subgroup →ₗ[
    LevelHeckeAlgebra ℂ (inverseOpposite U.obj).subgroup]
    fixedVectors (towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
      (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation
      (inverseOpposite U.obj).subgroup

/-! ### The transfer to the λ-adic statement -/

omit [Algebra K ℂ]

set_option hygiene false in
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- With the transporter-natural comparison, complex Betti occurrence gives the exact
λ-adic multiplicity, including the scalar extension of the tower to its own field. -/
theorem cmHarrisMiddleDegreeOccurs_of_complexBettiOccurrence
    (j : K →+* ℂ) (U : SmallCMLevel D) (u : uniformization) (hdiv : D.IsDivision)
    (hπ : IsAdmissible πf)
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid)
    (hBetti : letI : Algebra K ℂ := j.toAlgebra
      TowerFixedVectorComparison (cmHarrisBettiComponentLevelCohomology D C ρ u.index r ⋙
        trivialModuleAction K) →
        Nontrivial (cmHarrisComplexBettiTowerHeckeMultiplicity D C ρ πf u.index r U)) :
    CMHarrisMiddleDegreeOccurs.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid ρ πf U := by
  intro ℓ _ _ lam hfix
  let B := cmHarrisBettiComponentLevelCohomology D C ρ u.index r
  let hB := isLevelTrivial_cmHarrisBettiComponentLevelCohomology D C ρ u.index r
  let H := cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam r
  let hH := isLevelTrivial_cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam r
  obtain ⟨e⟩ := hnat u hdiv ℓ lam r
  let α : B ⋙ ModuleCat.extendScalars (algebraMap K (FiniteCompletion K lam.1)) ≅
      H ⋙ Action.forget (ModuleCat.{0} (FiniteCompletion K lam.1))
        (Field.absoluteGaloisGroup F) := e.symm
  have hfixB := towerFixedVectorComparison_of_scalarExtensionIso B H hB α hfix
  let : Algebra K ℂ := j.toAlgebra
  let HC := cmHarrisComplexBettiLevelCohomology D C ρ u.index r
  let hHC := isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ u.index r
  let αC : B ⋙ ModuleCat.extendScalars (algebraMap K ℂ) ≅
      HC ⋙ Action.forget (ModuleCat.{0} ℂ) (PUnit : Type) :=
    eqToIso (congrArg (fun T => B ⋙ T) (extensionUsingAlgebra_eq (k := K) (L := ℂ)).symm)
  let : Module.Finite K (fixedVectors πf (inverseOpposite U.obj).subgroup) :=
    hπ.2 (inverseOpposite U.obj).openSubgroup
  let J := inverseOpposite U.obj
  have hnon := (LevelHecke.nontrivial_heckeHom_iff_of_baseChange J
    (LevelHecke.fixedVectorsBaseChangeEquiv ℂ πf hπ.1 J.subgroup)
    (towerFixedVectorsBaseChangeEquivOfIso B HC hB hHC U αC)
    (LevelHecke.fixedVectorsBaseChangeEquiv_doubleCoset ℂ πf hπ.1 J)
    (towerFixedVectorsBaseChangeEquivOfIso_doubleCoset B HC hB hHC U αC)).mp (hBetti hfixB)
  let eX := LevelHecke.fixedVectorsBaseChangeEquiv (FiniteCompletion K lam.1) πf hπ.1 J.subgroup
  let eY := towerFixedVectorsBaseChangeEquivOfIso B H hB hH U α
  have hLambda : Nontrivial (fixedVectors (baseChangeRepresentation (FiniteCompletion K lam.1) πf)
      J.subgroup →ₗ[LevelHeckeAlgebra (FiniteCompletion K lam.1) J.subgroup]
        fixedVectors (towerAction H hH).V.representation J.subgroup) := by
    refine (LevelHecke.nontrivial_heckeHom_iff_of_baseChange (k := K)
      (L := FiniteCompletion K lam.1)
      (XL := fixedVectors (baseChangeRepresentation (FiniteCompletion K lam.1) πf) J.subgroup)
      (YL := fixedVectors (towerAction H hH).V.representation J.subgroup) J eX eY ?_ ?_).mpr hnon
    · exact LevelHecke.fixedVectorsBaseChangeEquiv_doubleCoset
        (FiniteCompletion K lam.1) πf hπ.1 J
    · exact towerFixedVectorsBaseChangeEquivOfIso_doubleCoset B H hB hH U α
  have hrep : baseChangeRepresentation (FiniteCompletion K lam.1) πf =
      (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf := by
    ext g t
    rfl
  rw [hrep] at hLambda
  exact (nontrivial_towerHeckeMultiplicity_self_iff H hH
    ((Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf) U).mpr hLambda

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
