import Langlands.Shimura.PEL.HarrisTaylorCMCompletedGeometricAnalyticTower
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticEtaleLevels
import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransportLaws
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower
import Langlands.Cohomology.SemilinearQuasiEtaleConstantPresheaf
import Langlands.Geometry.Analytic.CompletedGaloisQuasiEtaleTransfer

/-! # The adelic tower of completed geometric smooth cohomology with constant coefficients

The local analytic CM tower over the finite-place completion, with the norm extending the
`p`-adic norm, as a diagram of Hausdorff analytic spaces with étale transporters. After scalar
extension to the completed algebraic closure with the action of the local absolute Galois
group, its smooth cohomology with constant coefficients is a presheaf on the small levels.
Elements of a level act trivially on it, and its colimit over the small levels is a smooth
representation of the finite adelic points with a commuting action of the local absolute
Galois group.
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite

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
open Langlands.Analytic.SpaceOverField
open Langlands.Analytic.SaturatedAtlasPresentation (etale groundFieldExtensionEtale
  strongEtaleSmallIndexComparison)
open Langlands.Analytic.SchemeAnalytification
open Langlands.Global.CompletionPadic
open Langlands.Sheaf.Equivariant
open Langlands.Shimura.Coefficients
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
open Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

/-- A composite functor sends an endomorphism to the identity when the first functor does. -/
private theorem comp_map_eq_id {I J K : Type*} [Category I] [Category J] [Category K]
    (T : I ⥤ J) (S : J ⥤ K) {c : I} (a : c ⟶ c) (ha : T.map a = 𝟙 _) :
    (T ⋙ S).map a = 𝟙 _ := by
  rw [CategoryTheory.Functor.comp_map, ha, CategoryTheory.Functor.map_id]
  rfl

/-- A lift to a full subcategory sends an endomorphism to the identity when the functor does. -/
private theorem lift_map_eq_id {I J : Type*} [Category I] [Category J] (P : ObjectProperty J)
    (T : I ⥤ J) (hT : ∀ c, P (T.obj c)) {c : I} (a : c ⟶ c) (ha : T.map a = 𝟙 _) :
    (ObjectProperty.lift P T hT).map a = 𝟙 _ :=
  ObjectProperty.hom_ext _ ha

variable (v : Global.FinitePlace F)

local notation "localField" => Global.FiniteCompletion F v
local notation "prime" => residuePrime v
local notation "galois" => Field.absoluteGaloisGroup localField
local notation "K₀" => cmCompletionSpectralField v

local notation "schemes" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "baseTower" => cmCompletionSpectralAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "hausdorffTower" => cmCompletionSpectralHausdorffTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v
local notation "completedTower" => cmCompletedGeometricAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- A transporter whose scheme map is the identity acts by the identity on the local tower of
Hausdorff analytic spaces with the spectral norm. The base-changed separated scheme map is
then the identity, hence so are its analytification and the corresponding compatible arrow. -/
theorem cmCompletionSpectralHausdorffTower_map_eq_id {U : SmallCMLevel D} (a : U ⟶ U)
    (ei : (schemes).map a = 𝟙 _) : (hausdorffTower).map a = 𝟙 _ := by
  let := cmCompletionSpectralNorm v
  let := (cmCompletionSpectralField v).ultrametric
  let := (cmCompletionSpectralField v).complete
  let B := representedCMOverTower D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor (chosenCMLevelRepresentation D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
  let P := Over.pullback (cmFieldExtensionMap (F := F) localField)
  have he : B.map a = 𝟙 (B.obj U) := Over.OverMorphism.ext ei
  have hs : (cmFieldSeparatedTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q localField).map a = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    exact (congrArg (fun b => P.map b) he).trans (P.map_id (B.obj U))
  have hb : (baseTower).map a = 𝟙 _ := comp_map_eq_id _ _ a hs
  exact lift_map_eq_id _ _ _ a (comp_map_eq_id _ _ a hb)

/-- An element of a small level acts by the identity on the local tower of Hausdorff analytic
spaces with the spectral norm. -/
theorem cmCompletionSpectralHausdorffTower_map_eq_id_of_mem {U : SmallCMLevel D} (a : U ⟶ U)
    (ha : a.hom.element ∈ U.obj.subgroup) : (hausdorffTower).map a = 𝟙 _ :=
  cmCompletionSpectralHausdorffTower_map_eq_id D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v a
    (cmSchemeTower_map_eq_id_of_mem D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q a ha)

variable (hEt : ∀ {U V : SmallCMLevel D} (a : V ⟶ U),
  Etale ((cmSchemeTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q).map a))

include hEt in
/-- If the transporters of the represented scheme tower are étale, the transporters of the local
CM tower of saturated presentations over the finite-place completion with the spectral norm are
étale: this is the étale slice `cmFieldAnalyticEtaleLevels`. -/
theorem cmCompletionSpectralAnalyticTower_map_etale {V U : SmallCMLevel D} (a : V ⟶ U) :
    @etale.{0, 0} localField (cmCompletionSpectralNorm v).toNormedField
      (cmCompletionSpectralField v).ultrametric (cmCompletionSpectralField v).complete _ _
      ((baseTower).map a) := by
  let := cmCompletionSpectralNorm v
  let := (cmCompletionSpectralField v).ultrametric
  let := (cmCompletionSpectralField v).complete
  exact ((cmFieldAnalyticEtaleLevels D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q localField hEt strongEtaleSmallIndexComparison U).obj
      (Over.mk a)).prop

set_option quotPrecheck false in
local notation "hausdorffTowerEtale" => etale_lift_saturationInverse_map (K := K₀) (baseTower)
  (cmCompletionSpectralAnalyticTower_map_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v hEt)
  (fun U => ((hausdorffTower).obj U).property)

include hEt in
/-- If the transporters of the represented scheme tower are étale, the underlying arrows of the
completed geometric tower transfer quasi-étale test arrows. -/
theorem cmCompletedGeometricAnalyticTower_map_quasiEtaleTransfer {V U : SmallCMLevel D}
    (a : V ⟶ U) : QuasiEtaleTransfer (SemilinearGSpace.forget.map ((completedTower).map a)) := by
  exact @quasiEtaleTransfer_completedGaloisSemilinearExtension_map.{0, 0} prime _ localField
    (cmCompletionSpectralNorm v).toNormedField (padicField v).canonicalNormedAlgebra
    (padicFinite v) (cmCompletionSpectralField v).ultrametric
    (cmCompletionSpectralField v).complete groundFieldExtensionEtale.{0, 0, 0} _ _
    ((hausdorffTower).map a) (hausdorffTowerEtale a)

/-- An endomorphism that the represented scheme tower sends to the identity has identity
underlying arrow in the completed geometric tower. -/
theorem cmCompletedGeometricAnalyticTower_forget_map_eq_id {U : SmallCMLevel D} (a : U ⟶ U)
    (ei : (schemes).map a = 𝟙 _) :
    SemilinearGSpace.forget.map ((completedTower).map a) = 𝟙 _ := by
  have e : (completedTower).map a = 𝟙 _ := comp_map_eq_id _ _ a
    (cmCompletionSpectralHausdorffTower_map_eq_id D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v a ei)
  rw [e, CategoryTheory.Functor.map_id]

variable (ref : ∀ U : SmallCMLevel D, (semilinearCompactLiftSystem
    ((cmCompletedGeometricAnalyticTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v).obj U).obj.ρAut).HasFiniteEquivariantRefinements
      (varyingFieldTwistedQuasiEtaleTopology
        ((cmCompletedGeometricAnalyticTower D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v).obj U).obj.ρAut))
  (R : Type) [CommRing R]

/-- The smooth cohomology with constant coefficients of the local analytic CM tower after
scalar extension to the completed algebraic closure, as a presheaf on the small levels with
values in functors from modules to smooth representations of the local absolute Galois group.
At `U` a module `N` goes to the degree-`d` smooth cohomology of the constant smooth sheaf of
`N` on the completed geometric space of level `U`; a transporter acts by the pullback map along
its scalar-extended analytic map. Scalars are in the universe-one copy `ULift R` of `R`. -/
def cmCompletedConstantSmoothCohomologyPresheaf (d : ℕ) :
    (SmallCMLevel D)ᵒᵖ ⥤
      (ModuleCat.{1} (ULift.{1, 0} R) ⥤ SmoothRep.{1, 0, 1} (ULift.{1, 0} R) galois) :=
  semilinearConstantSmoothCohomologyPresheaf.{0, 0, 0, 0} (ULift.{1, 0} R) completedTower
    (fun a => cmCompletedGeometricAnalyticTower_map_quasiEtaleTransfer D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v hEt a) ref d

local notation "constantPresheaf" => cmCompletedConstantSmoothCohomologyPresheaf D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q v hEt ref R

/-- An element of a small level acts by the identity on the constant-coefficient completed
cohomology presheaf. -/
theorem cmCompletedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem (d : ℕ)
    {U : SmallCMLevel D} (a : U ⟶ U) (ha : a.hom.element ∈ U.obj.subgroup) :
    (constantPresheaf d).map a.op = 𝟙 _ :=
  semilinearConstantSmoothCohomologyPresheaf_map_eq_id.{0, 0, 0, 0} (ULift.{1, 0} R)
    completedTower
    (fun b => cmCompletedGeometricAnalyticTower_map_quasiEtaleTransfer D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v hEt b) ref d a
    (cmCompletedGeometricAnalyticTower_forget_map_eq_id D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v a
      (cmSchemeTower_map_eq_id_of_mem D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q a ha))

/-- The constant-coefficient completed cohomology of the levels with coefficients in a fixed
module `N`, as a presheaf on the small levels of modules with an action of the local absolute
Galois group. -/
def cmCompletedConstantSmoothCohomologyLevels (d : ℕ) (N : ModuleCat.{1} (ULift.{1, 0} R)) :
    (SmallCMLevel D)ᵒᵖ ⥤ Action (ModuleCat.{1} (ULift.{1, 0} R)) galois :=
  constantPresheaf d ⋙ (CategoryTheory.evaluation _ _).obj N ⋙
    (smoothRepProperty.{1, 0, 1} (ULift.{1, 0} R) galois).ι ⋙
      Rep.RepToAction (ULift.{1, 0} R) galois

local notation "levels" => cmCompletedConstantSmoothCohomologyLevels D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v hEt ref R

/-- Elements of each small level act trivially on the level presheaf. -/
theorem cmCompletedConstantSmoothCohomologyLevels_isLevelTrivial (d : ℕ)
    (N : ModuleCat.{1} (ULift.{1, 0} R)) : IsLevelTrivial (levels d N) := by
  intro U k hk
  change (Rep.RepToAction (ULift.{1, 0} R) galois).map
    ((smoothRepProperty.{1, 0, 1} (ULift.{1, 0} R) galois).ι.map
      (((constantPresheaf d).map (restrictedSelfArrow _ U k hk).op).app N)) = 𝟙 _
  rw [cmCompletedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v hEt ref R d
    (restrictedSelfArrow _ U k hk) hk]
  rw [NatTrans.id_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

variable [Module.Finite ℚ A]

/-- The colimit over the small levels of the constant-coefficient completed geometric smooth
cohomology with coefficients in `N`: a smooth representation of the finite adelic points, on
which `g` acts through the transporter with element `op g⁻¹`, with the commuting action of the
local absolute Galois group through its action at every level. -/
def cmCompletedConstantSmoothCohomologyTowerAction (d : ℕ) (N : ModuleCat.{1} (ULift.{1, 0} R)) :
    Action (SmoothRep.{1, 0, 1} (ULift.{1, 0} R) D.rationalInvolution.FiniteAdelicPoints) galois :=
  smoothRepActionPullback (levels d N)
    (cmCompletedConstantSmoothCohomologyLevels_isLevelTrivial D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v hEt ref R d N)
    (inverseOppositeHom D.rationalInvolution) (continuous_inverseOppositeHom D.rationalInvolution)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
