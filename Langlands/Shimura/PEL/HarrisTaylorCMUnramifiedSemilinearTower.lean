import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedAnalyticTower
import Langlands.Global.FiniteCompletionUnramifiedAnalyticFields
import Langlands.Geometry.Analytic.GroundFieldExtensionEquivariantFunctor
import Langlands.Geometry.Analytic.GroundFieldExtensionSemilinearPoints
import Langlands.Geometry.Analytic.FixedFieldNormalization
import Langlands.Geometry.Analytic.LocalizedGroundFieldSaturationComparison

/-! # The semilinear Galois action on the scalar-extended CM tower -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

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

open Langlands.Analytic (CompleteUltrametricField SpaceOverField)
open Langlands.Analytic.CompleteUltrametricField (localizedExtend localizedSaturationExtendIso)
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationEquivalence)
open Langlands.Analytic.SaturatedAtlasPresentation (LocalizedCategory localizedSpaceFunctor)
open Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)
open Langlands.Analytic.SpaceOverField
open Langlands.Global.FiniteCompletion

variable (v : Global.FinitePlace F)

local notation "K₀" => unramifiedBaseAnalyticField v
local notation "K₁" => unramifiedCompletedAnalyticField v
local notation "fieldInclusion" => unramifiedAnalyticFieldInclusion v
local notation "galois" => UnramifiedGaloisGroup v

private abbrev saturationEquivalence (K : CompleteUltrametricField.{0}) :
    K.CompatibleAnalyticCategory.{0, 0} ≌ LocalizedCategory.{0, 0, 0} (K := K) :=
  localizedSaturationEquivalence (K := K)

/-- Scalar extension from the saturated local analytic category with the
unramified Galois action on the extended spaces. -/
def cmUnramifiedSemilinearScalarExtension :
    @LocalizedCategory.{0, 0, 0} K₀ (K₀).normedField (K₀).ultrametric (K₀).complete ⥤
      Action SpaceOverField.{0, 0} galois :=
  (saturationEquivalence K₀).inverse ⋙ coefficientEquivariantScalarExtension fieldInclusion ⋙
    Action.res SpaceOverField (unramifiedIsometricGaloisAction v)

local notation "baseTower" => cmUnramifiedBaseAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "scalarTower" => cmUnramifiedScalarExtendedAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- The local CM tower in the compatible localization, using the equivalence with
saturated analytic atlases. -/
abbrev cmUnramifiedCompatibleBaseAnalyticTower :
    SmallCMLevel D ⥤ CompleteUltrametricField.CompatibleAnalyticCategory.{0, 0} K₀ :=
  baseTower ⋙ (saturationEquivalence K₀).inverse

local notation "compatibleBaseTower" => cmUnramifiedCompatibleBaseAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- Scalar extension of the local CM tower with the semilinear action of the
unramified Galois group. Level and Hecke transporters are equivariant arrows. -/
def cmUnramifiedSemilinearAnalyticTower : SmallCMLevel D ⥤ Action SpaceOverField.{0, 0} galois :=
  baseTower ⋙ cmUnramifiedSemilinearScalarExtension v

local notation "semilinearTower" => cmUnramifiedSemilinearAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- The field map of each semilinear arrow is the inverse of the completed
unramified automorphism acting on its coefficients. -/
theorem cmUnramifiedSemilinearAnalyticTower_fieldMap (U : SmallCMLevel D) (σ : galois) :
    fieldMap (((semilinearTower).obj U).ρ σ).asHom =
      coefficientFieldMap (unramifiedIsometricGaloisAction v σ⁻¹) :=
  unramifiedAnalyticScalarAction_fieldMap v ((compatibleBaseTower).obj U) σ

/-- At each level the unramified Galois action on analytic points is jointly continuous
for the Krull topology and the topology of the analytic space. -/
theorem cmUnramifiedSemilinearAnalyticTower_continuous (U : SmallCMLevel D) :
    Continuous (fun p : galois × underlyingSpaceFunctor.obj ((semilinearTower).obj U).V =>
      underlyingMap (((semilinearTower).obj U).ρ p.1).asHom p.2) :=
  continuous_underlyingCoefficientAction fieldInclusion ((compatibleBaseTower).obj U)
    (unramifiedIsometricGaloisAction v) (unramifiedIsometricGaloisAction_orbitContinuous v)

/-- The scalar extension projections form a natural map of varying-field towers. -/
def cmUnramifiedSemilinearProjection :
    semilinearTower ⋙ Action.forget SpaceOverField galois ⟶
      compatibleBaseTower ⋙ fixedFieldAnalyticInclusion K₀ where
  app U := scalarExtensionArrow (withField K₀ ((compatibleBaseTower).obj U)) fieldInclusion
  naturality _ _ f := scalarExtendedFunctor_projection fieldInclusion ((compatibleBaseTower).map f)

/-- The projection to the local CM tower is fixed by the semilinear action. -/
theorem cmUnramifiedSemilinearProjection_invariant (U : SmallCMLevel D) (σ : galois) :
    (((semilinearTower).obj U).ρ σ).asHom ≫
      (cmUnramifiedSemilinearProjection D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v).app U =
      (cmUnramifiedSemilinearProjection D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v).app U :=
  coefficientLift_comp_projection fieldInclusion ((compatibleBaseTower).obj U)
    (unramifiedIsometricGaloisAction v σ)

/-- The existing saturated scalar-extended CM tower is naturally isomorphic to the
saturation of the fixed-field scalar extension underlying the semilinear tower. -/
def cmUnramifiedScalarExtendedSaturationIso :
    scalarTower ≅ (compatibleBaseTower ⋙ localizedExtend fieldInclusion) ⋙
      (saturationEquivalence K₁).functor := by
  let baseSaturation := saturationEquivalence K₀
  letI : NormedField (Global.FiniteCompletion F v) := (unramifiedBaseNormedField v).toNormedField
  let extend (a : NormedAlgebra (Global.FiniteCompletion F v) (CompletedUnramified v)) :=
    @localizedFunctor.{0, 0, 0, 0} K₀ (K₀).normedField (K₀).ultrametric (K₀).complete
      K₁ (K₁).normedField (K₁).ultrametric (K₁).complete a
  let previous := extend (completedUnramifiedNormedAlgebra v)
  have eq : extend (fieldInclusion).normedAlgebra = previous :=
    congrArg extend (unramifiedAnalyticFieldInclusion_normedAlgebra v)
  let compare : baseSaturation.functor ⋙ previous ≅
      localizedExtend fieldInclusion ⋙ (saturationEquivalence K₁).functor :=
    eqToIso (congrArg (fun T => baseSaturation.functor ⋙ T) eq.symm) ≪≫
      localizedSaturationExtendIso fieldInclusion
  exact (Functor.isoWhiskerRight (Functor.isoWhiskerLeft baseTower baseSaturation.counitIso)
      previous).symm ≪≫ Functor.isoWhiskerLeft compatibleBaseTower compare

/-- The scalar-extended tower in saturated atlases and the semilinear tower have
naturally isomorphic underlying point towers. -/
def cmUnramifiedSemilinearPointTowerIso :
    scalarTower ⋙ localizedSpaceFunctor ≅
      (semilinearTower ⋙ Action.forget SpaceOverField galois) ⋙ underlyingSpaceFunctor := by
  let ext := compatibleBaseTower ⋙ localizedExtend fieldInclusion
  let equalSpaces : (saturationEquivalence K₁).functor ⋙ localizedSpaceFunctor =
      CompleteUltrametricField.underlyingSpace.{0, 0} K₁ :=
    Langlands.Analytic.CompatibleAtlasPresentation.localizedSaturationEquivalence_spaceFunctor
  let fibreSpaces : CompleteUltrametricField.underlyingSpace.{0, 0} K₁ ≅ fixedFieldAnalyticInclusion K₁ ⋙
      underlyingSpaceFunctor.{0, 0} :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp, Functor.comp_map]
        using (underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion (K := K₁) _).symm)
  exact Functor.isoWhiskerRight
    (cmUnramifiedScalarExtendedSaturationIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v) localizedSpaceFunctor ≪≫
    Functor.isoWhiskerLeft ext (eqToIso equalSpaces ≪≫ fibreSpaces)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
