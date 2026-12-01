import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleStatement
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariantsStatement
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelTowerAdmissible
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-!
# Reduction of the admissibility of the CM `λ`-adic tower to statements at finite level

The fixed-vector comparison, admissibility and Galois continuity of the CM `λ`-adic tower
cohomology `H^d(S, W)_λ` (`CMHarrisLambdaTowerAdmissibleContinuousStatement`) follow from the
normal-level invariants statement `CMHarrisLambdaNormalInvariantsStatement`, the
finite-dimensionality of every level `H^d(S_U ×_F F̄, W)_λ`, and the continuity of the Galois
orbits at every level. See `HarrisTaylorCMLambdaAdmissibleReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.ContinuousGaloisAction (HasContinuousOrbits)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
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

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

variable (l : FinitePlacesAbove K p) (degree : ℕ)

section Generic

variable {R : Type} [Field R] {Γ : Type} [Monoid Γ]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- For a level-trivial presheaf on the small CM levels with values in vector spaces over a
field `R`, injectivity of restriction to normal sublevels together with the fact that every
class invariant under the arrows `⟨g⁻¹⟩ : V ⟶ V`, `g ∈ U`, is a restriction gives the
fixed-vector comparison of the tower. The coefficients are a field, as for the `λ`-adic
cohomology below, so that the lemma applies to it without a change of ring structure. -/
theorem towerFixedVectorComparison_of_smallCMNormalInvariants
    (H : (SmallCMLevel D)ᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hH : IsLevelTrivial H)
    (hinj : ∀ (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
      [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal],
      Function.Injective (H.map (smallCMInclusion D hVU).op).hom.hom)
    (hinv : ∀ (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
      [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (y : (H.obj (op V)).V),
      (∀ g : U.obj.subgroup,
        (H.map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom y = y) →
      y ∈ Set.range (H.map (smallCMInclusion D hVU).op).hom.hom) :
    TowerFixedVectorComparison H := by
  intro U
  refine fixedVectorComparison_of_normal (H ⋙ Action.forget (ModuleCat.{0} R) Γ)
    (isLevelTrivial_forget H hH) (fun U V hVU _ => hinj U V hVU)
    (fun U V hVU _ y hy => ?_) U
  refine hinv U V hVU y fun g => hy (smallCMNormalInverseArrow D U V hVU g) ?_
  rw [smallCMNormalInverseArrow_element]
  exact U.obj.subgroup.inv_mem g.2

end Generic

set_option hygiene false in
local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree

set_option hygiene false in
local notation "hHlev" => isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree

set_option hygiene false in
local notation "hNstmt" => CMHarrisLambdaNormalInvariantsStatement D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree

/-- The injectivity half of `CMHarrisLambdaNormalInvariantsStatement`, in the form of the first
hypothesis of `towerFixedVectorComparison_of_smallCMNormalInvariants`. -/
theorem cmHarrisLambda_injective_of_normalInvariants (hN : hNstmt)
    (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] :
    Function.Injective ((Hlev).map (smallCMInclusion D hVU).op).hom.hom :=
  (hN U V hVU).1

set_option maxHeartbeats 400000 in
/-- The image half of `CMHarrisLambdaNormalInvariantsStatement`, in the form of the second
hypothesis of `towerFixedVectorComparison_of_smallCMNormalInvariants`: a class at level `V`
fixed by the arrows `⟨g⁻¹⟩ : V ⟶ V`, `g ∈ U`, is restricted from level `U`. -/
theorem cmHarrisLambda_mem_range_of_normalInvariants (hN : hNstmt)
    (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] (y : ((Hlev).obj (op V)).V)
    (hy : ∀ g : U.obj.subgroup,
      ((Hlev).map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom y = y) :
    y ∈ Set.range ((Hlev).map (smallCMInclusion D hVU).op).hom.hom := by
  have hrange := (hN U V hVU).2
  have hmem := (Set.ext_iff.mp hrange y).2
  exact hmem hy

set_option maxHeartbeats 400000 in
/-- `CMHarrisLambdaNormalInvariantsStatement` gives the fixed-vector comparison of the CM
`λ`-adic tower. -/
theorem cmHarrisLambdaTowerFixedVectorComparison_of_normalInvariants (hN : hNstmt) :
    CMHarrisLambdaTowerFixedVectorComparison D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree :=
  towerFixedVectorComparison_of_smallCMNormalInvariants D (Hlev) (hHlev)
    (cmHarrisLambda_injective_of_normalInvariants D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree hN)
    (cmHarrisLambda_mem_range_of_normalInvariants D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree hN)

/-- Reduction of `CMHarrisLambdaTowerAdmissibleContinuousStatement` to finite level: the
normal-level invariants statement `CMHarrisLambdaNormalInvariantsStatement`, together with
finite-dimensionality over `K_λ` of every level `H^d(S_U ×_F F̄, W)_λ` and continuity of the
Galois orbits at every level (both allowed to use that `A` is a division algebra), gives the
fixed-vector comparison and admissibility of the `λ`-adic tower and the continuity of the
Galois action on its vectors fixed by every compact open subgroup. -/
theorem cmHarrisLambdaTowerAdmissibleContinuous_of_levels (hN : hNstmt)
    (hfin : (∀ a : A, a ≠ 0 → IsUnit a) → ∀ U : SmallCMLevel D,
      Module.Finite (FiniteCompletion K l.1) ((Hlev).obj (op U)).V)
    (hcont : (∀ a : A, a ≠ 0 → IsUnit a) → ∀ U : SmallCMLevel D,
      HasContinuousOrbits ((Hlev).obj (op U))) :
    CMHarrisLambdaTowerAdmissibleContinuousStatement D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree := by
  intro hdiv
  have hfix : TowerFixedVectorComparison (Hlev) :=
    cmHarrisLambdaTowerFixedVectorComparison_of_normalInvariants D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      q p ρ existence geometry hRigid l degree hN
  have hadm : Langlands.IsAdmissible (towerAction (Hlev) (hHlev)).V.representation :=
    isAdmissible_towerAction (Hlev) (hHlev) hfix (hfin hdiv)
  have hcontJ : ∀ J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
      HasContinuousOrbits ((LevelHecke.fixedVectorsActionFunctor (FiniteCompletion K l.1)
        (Field.absoluteGaloisGroup F) J.subgroup).obj (towerAction (Hlev) (hHlev))) :=
    hasContinuousOrbits_towerCompactOpenFixedVectors (Hlev) (hHlev) hfix (hcont hdiv)
  exact ⟨hfix, hadm, hcontJ⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
