import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientRestriction
import Langlands.Geometry.Analytic.SchemeAnalytificationFiniteProperness
import Langlands.Sheaf.Equivariant.AnalyticEtaleDerivedProperRestrictionLaws

/-! # Proper étale compactly supported restriction along analytic CM transporters -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

open Langlands.Shimura.Coefficients Opposite
open Langlands.Sheaf.Equivariant.Analytic
open Langlands.Analytic

variable {V U : SmallCMLevel D} (k : V ⟶ U) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "fieldSeparated" => cmFieldSeparatedTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

open Langlands.Geometry.EtalePullback (restriction)

local notation "space" V => Functor.obj anTower V

/-- A finite transporter induces a proper map on the represented local analytic spaces. -/
theorem cmFieldAnalyticTower_map_isProper (hFinite : IsFinite ((original).map k)) :
    IsProperMap (localizedSpaceFunctor.map ((anTower).map k)) := by
  let X := (fieldSeparated).obj V
  let Y := (fieldSeparated).obj U
  let d := (fieldSeparated).map k
  let : LocallyOfFiniteType X.obj.hom := X.property.1
  let : LocallyOfFiniteType Y.obj.hom := Y.property.1
  let : IsSeparated X.obj.hom := X.property.2
  let : IsSeparated Y.obj.hom := Y.property.2
  let : IsFinite d.hom.left := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (cmFieldSchemeTower_map_isPullback D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal k) hFinite
  change IsProperMap (localizedSpaceFunctor.map (Localized.map kLocal X.obj.hom Y.obj.hom
    d.hom.left (Over.w d.hom))).hom
  rw [Localized.underlying_map]
  exact isProperMap_analytification_of_finite kLocal X.obj.hom Y.obj.hom d.hom.left (Over.w d.hom)

variable (R : Type) [CommRing R]

local notation "anCoefficients" => cmFieldAnalyticCoefficientPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} R
set_option quotPrecheck false in
local notation "scalarLift" =>
  ModuleCat.restrictScalars.{1} (ULift.ringEquiv : liftedRing ≃+* R).toRingHom

private def restrictionScalarsIso {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {X Y : LocalizedCategory.{0, 0, 0} (K := K)}
    {f : X ⟶ Y} (hf : etale f) :
    etaleCoefficientULift Y R ⋙ etaleRestriction.{0, 0, 1} hf liftedRing ≅
      EtaleSite.restriction (ModuleCat.{1} R) hf ⋙ etaleCoefficientULift X R :=
  EtaleSite.restrictionSheafComposeIso (scalarLift) hf

private abbrev cmFieldAnalyticMapEtale (hk : Etale ((original).map k)) :
    etale ((anTower).map k) :=
  etale_localizedAnalytification_map kLocal ((fieldSeparated).map k)
    (cmFieldSchemeTower_map_etale D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal k hk) hSmall

local notation "anEtale" => cmFieldAnalyticMapEtale D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

set_option quotPrecheck false in
local notation "liftAt" T:max => etaleCoefficientULift (space T) R
set_option quotPrecheck false in
local notation "liftedCoefficients" T:max => anCoefficients T hSmall R ⋙ liftAt T

local notation "coeffRestriction" => cmFieldAnalyticCoefficientRestrictionIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal

/-- Restriction of the actual analytic coefficients also commutes with the scalar
lift to the universe of the compactly supported complex. -/
def cmFieldAnalyticLiftedCoefficientRestrictionIso (hk : Etale ((original).map k)) :
    let : Etale ((original).map k) := hk
    liftedCoefficients U ⋙ etaleRestriction.{0, 0, 1} (anEtale k hSmall hk) liftedRing ≅
      restriction ((original).map k) (ModuleCat.{0} R) ⋙ liftedCoefficients V := by
  let : Etale ((original).map k) := hk
  exact Functor.isoWhiskerLeft (anCoefficients U hSmall R)
      (restrictionScalarsIso R (anEtale k hSmall hk)) ≪≫
    Functor.isoWhiskerRight (coeffRestriction k hSmall R hk) (liftAt V)

local notation "liftedRestriction" => cmFieldAnalyticLiftedCoefficientRestrictionIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal

open Langlands.Geometry.EtalePullback (restrictionCongr restrictionId restrictionComp)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 1600 in
/-- The lifted coefficient comparison agrees with the canonical identity restrictions
on the scheme and analytic sides. -/
theorem cmFieldAnalyticLiftedCoefficientRestrictionIso_id
    (hk : Etale ((original).map (𝟙 U)))
    (P : Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} R)) :
    let : Etale ((original).map (𝟙 U)) := hk
    (liftedRestriction (𝟙 U) hSmall R hk).hom.app P ≫
        (liftedCoefficients U).map
          ((restrictionCongr R ((original).map_id U) ≪≫ restrictionId (ModuleCat.{0} R)).hom.app P) =
      (EtaleSite.restrictionId (ModuleCat.{1} liftedRing)
        (anEtale (𝟙 U) hSmall hk) ((anTower).map_id U)).hom.app ((liftedCoefficients U).obj P) := by
  let : Etale ((original).map (𝟙 U)) := hk
  let hAn := anEtale (𝟙 U) hSmall hk
  have hC := cmFieldAnalyticCoefficientRestrictionIso_id D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal hSmall R hk P
  dsimp only at hC
  rw [analytifiedEtaleRestrictionId_of_eq] at hC
  dsimp only [Iso.trans_hom, NatTrans.comp_app] at hC
  dsimp only [cmFieldAnalyticLiftedCoefficientRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map]
  rw [Category.assoc, ← (liftAt U).map_comp, hC]
  exact EtaleSite.restrictionSheafComposeIso_id (scalarLift) hAn ((anTower).map_id U)
    ((anCoefficients U hSmall R).obj P)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 2000 in
/-- The lifted coefficient comparisons on two étale transporters compose under
the canonical restrictions of their composite. -/
theorem cmFieldAnalyticLiftedCoefficientRestrictionIso_comp {W : SmallCMLevel D}
    (l : W ⟶ V) (hk : Etale ((original).map k)) (hl : Etale ((original).map l))
    (hkl : Etale ((original).map (l ≫ k)))
    (P : Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} R)) :
    let : Etale ((original).map k) := hk
    let : Etale ((original).map l) := hl
    let : Etale ((original).map (l ≫ k)) := hkl
    let hAn := anEtale k hSmall hk
    let hAn' := anEtale l hSmall hl
    let hAn₀ := anEtale (l ≫ k) hSmall hkl
    ((etaleRestriction.{0, 0, 1} hAn' liftedRing).map
        ((liftedRestriction k hSmall R hk).hom.app P) ≫
      (liftedRestriction l hSmall R hl).hom.app
        ((restriction ((original).map k) (ModuleCat.{0} R)).obj P)) ≫
      (liftedCoefficients W).map
        ((restrictionComp ((original).map k) (ModuleCat.{0} R) ((original).map l) ≪≫
          restrictionCongr R ((original).map_comp l k).symm).hom.app P) =
    (EtaleSite.restrictionComp (ModuleCat.{1} liftedRing) hAn' hAn hAn₀
        ((anTower).map_comp l k)).hom.app ((liftedCoefficients U).obj P) ≫
      (liftedRestriction (l ≫ k) hSmall R hkl).hom.app P := by
  let : Etale ((original).map k) := hk
  let : Etale ((original).map l) := hl
  let : Etale ((original).map (l ≫ k)) := hkl
  let hAn := anEtale k hSmall hk
  let hAn' := anEtale l hSmall hl
  let hAn₀ := anEtale (l ≫ k) hSmall hkl
  let e := (anTower).map_comp l k
  let Q := (anCoefficients U hSmall R).obj P
  have hC := cmFieldAnalyticCoefficientRestrictionIso_comp D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal k hSmall R l hk hl hkl P
  dsimp only at hC
  rw [analytifiedEtaleRestrictionComp_of_eq] at hC
  case e => exact (fieldSeparated).map_comp l k
  dsimp only [Iso.trans_hom, NatTrans.comp_app] at hC
  let s := restrictionScalarsIso R hAn'
  have hNat := s.hom.naturality ((coeffRestriction k hSmall R hk).hom.app P)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hNat
  have hs := EtaleSite.restrictionSheafComposeIso_comp (scalarLift) hAn' hAn hAn₀ e Q
  dsimp only [cmFieldAnalyticLiftedCoefficientRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj]
  rw [(etaleRestriction.{0, 0, 1} hAn' liftedRing).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((etaleRestriction.{0, 0, 1} hAn' liftedRing).map
    ((liftAt V).map ((coeffRestriction k hSmall R hk).hom.app P))), hNat]
  simp only [Category.assoc]
  rw [← (liftAt W).map_comp, ← (liftAt W).map_comp, ← Category.assoc
    ((EtaleSite.restriction (ModuleCat.{1} R) hAn').map
      ((coeffRestriction k hSmall R hk).hom.app P))]
  refine (congrArg (fun t =>
    (etaleRestriction.{0, 0, 1} hAn' liftedRing).map
        ((restrictionScalarsIso R hAn).hom.app Q) ≫
      s.hom.app ((EtaleSite.restriction (ModuleCat.{1} R) hAn).obj Q) ≫
      (liftAt W).map t) hC).trans ?_
  change
    (etaleRestriction.{0, 0, 1} hAn' liftedRing).map
        ((restrictionScalarsIso R hAn).hom.app Q) ≫
      s.hom.app ((EtaleSite.restriction (ModuleCat.{1} R) hAn).obj Q) ≫
      (liftAt W).map
        ((EtaleSite.restrictionComp (ModuleCat.{1} R) hAn' hAn hAn₀ e).hom.app Q) =
    (EtaleSite.restrictionComp (ModuleCat.{1} liftedRing) hAn' hAn hAn₀ e).hom.app
        ((liftAt U).obj Q) ≫ (restrictionScalarsIso R hAn₀).hom.app Q at hs
  simpa only [Functor.map_comp, Category.assoc] using congrArg
    (fun t => t ≫ (liftAt W).map ((coeffRestriction (l ≫ k) hSmall R hkl).hom.app P)) hs

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))]

local notation "compactComplex" T:max => cmFieldAnalyticCompactComplexOf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal T hSmall R

set_option quotPrecheck false in
local notation "pointField" T:max => chooseCommonPointField.{0, 0, 0} (space T)
set_option quotPrecheck false in
local notation "pointAxioms" T:max =>
  EtaleSite.geometricPointStatement kLocal (pointField T).carrier (space T)
set_option quotPrecheck false in
local notation "compactOn" T:max =>
  etaleCompactComplex.{0, 0, 1, _} (pointField T).carrier (pointAxioms T) liftedRing

/-- The chosen common field supplies geometric points over every analytic point. -/
theorem cmChosenPointProjection_surjective {K : Type}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (X : LocalizedCategory.{0, 0, 0} (K := K)) :
    Function.Surjective (pointProjection (chooseCommonPointField.{0, 0, 0} X).carrier X) := by
  intro x
  obtain ⟨y, hy⟩ := (chooseCommonPointField.{0, 0, 0} X).projection_surjective (ULift.up x)
  exact ⟨y, congrArg ULift.down hy⟩

local notation "levelProper" => cmFieldAnalyticTower_map_isProper D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "levelHausdorff" => cmFieldAnalyticLevel_t2Space D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

private def compactPullback (hk : Etale ((original).map k)) (hf : IsFinite ((original).map k)) :
    compactOn U ⟶ etaleRestriction.{0, 0, 1} (anEtale k hSmall hk) liftedRing ⋙ compactOn V := by
  let : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  let : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  exact etaleCompactComplexRestriction.{0, 0, 1, w} (anEtale k hSmall hk) liftedRing
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U)
    (cmChosenPointProjection_surjective (space V)) (cmChosenPointProjection_surjective (space U))
    (levelProper k hf)

local notation "levelPullback" => compactPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

set_option maxHeartbeats 3600000 in
/-- An original étale and finite transporter acts on compactly supported analytic
complexes with any specified compatible map of the algebraic coefficient systems. -/
def cmFieldAnalyticCompactComplexRestriction (hk : Etale ((original).map k))
    (hf : IsFinite ((original).map k))
    (M : ℕᵒᵖ ⥤ Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕᵒᵖ ⥤ Sheaf ((original).obj V).smallEtaleTopology (ModuleCat.{0} R))
    (α : letI : Etale ((original).map k) := hk
      M ⋙ restriction ((original).map k) (ModuleCat.{0} R) ⟶ N) :
    (compactComplex U) M ⟶ (compactComplex V) N := by
  let : Etale ((original).map k) := hk
  exact Functor.whiskerLeft (M ⋙ liftedCoefficients U) (levelPullback k hSmall R hk hf) ≫
    Functor.whiskerRight
      (Functor.whiskerLeft M (liftedRestriction k hSmall R hk).hom ≫
        Functor.whiskerRight α (liftedCoefficients V)) (compactOn V)

local notation "compactRestriction" => cmFieldAnalyticCompactComplexRestriction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal
set_option quotPrecheck false in
local notation "coefficientSystem" T:max =>
  ℕᵒᵖ ⥤ Sheaf ((original).obj T).smallEtaleTopology (ModuleCat.{0} R)
set_option quotPrecheck false in
local notation "schemeRes" a:max => restriction ((original).map a) (ModuleCat.{0} R)
set_option quotPrecheck false in
local notation "schemeId" T:max =>
  restrictionCongr R ((original).map_id T) ≪≫ restrictionId (ModuleCat.{0} R)
set_option quotPrecheck false in
local notation "schemeComp" a:max b:max =>
  restrictionComp ((original).map a) (ModuleCat.{0} R) ((original).map b) ≪≫
    restrictionCongr R ((original).map_comp b a).symm

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 2000 in
/-- The identity transporter, with its canonical coefficient identification, acts
as the identity on the whole inverse system of compactly supported complexes. -/
theorem cmFieldAnalyticCompactComplexRestriction_id (hk : Etale ((original).map (𝟙 U)))
    (hf : IsFinite ((original).map (𝟙 U))) (M : coefficientSystem U) :
    let : Etale ((original).map (𝟙 U)) := hk
    compactRestriction (𝟙 U) hSmall R hk hf M M
      (Functor.whiskerLeft M (schemeId U).hom) = 𝟙 _ := by
  let : Etale ((original).map (𝟙 U)) := hk
  let : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  let hAn := anEtale (𝟙 U) hSmall hk
  let Δ := levelPullback (𝟙 U) hSmall R hk hf
  have hD := etaleCompactComplexRestriction_id_of_eq.{0, 0, 1, w} liftedRing (pointField U).carrier
    (pointAxioms U) (cmChosenPointProjection_surjective (space U)) hAn ((anTower).map_id U)
    (levelProper (𝟙 U) hf)
  apply NatTrans.ext
  funext i
  let P := M.obj i
  let Q := (liftedCoefficients U).obj P
  have hL := cmFieldAnalyticLiftedCoefficientRestrictionIso_id D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal hSmall R hk P
  exact (congrArg (fun t => Δ.app Q ≫ (compactOn U).map t) hL).trans
    (congrArg (fun t => NatTrans.app t Q) hD)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 2400 in
/-- The action of a composite transporter on compactly supported complexes agrees
with successive pullbacks whenever the algebraic coefficient maps compose. -/
theorem cmFieldAnalyticCompactComplexRestriction_comp {W : SmallCMLevel D}
    (l : W ⟶ V) (hk : Etale ((original).map k)) (hl : Etale ((original).map l))
    (hkl : Etale ((original).map (l ≫ k)))
    (fk : IsFinite ((original).map k)) (fl : IsFinite ((original).map l))
    (fkl : IsFinite ((original).map (l ≫ k)))
    (M : coefficientSystem U) (N : coefficientSystem V) (O : coefficientSystem W)
    (α : let : Etale ((original).map k) := hk
      M ⋙ schemeRes k ⟶ N)
    (β : let : Etale ((original).map l) := hl
      N ⋙ schemeRes l ⟶ O)
    (coeffComposite : let : Etale ((original).map (l ≫ k)) := hkl
      M ⋙ schemeRes (l ≫ k) ⟶ O)
    (hc : let : Etale ((original).map k) := hk
      let : Etale ((original).map l) := hl
      let : Etale ((original).map (l ≫ k)) := hkl
      Functor.whiskerLeft M (schemeComp k l).hom ≫ coeffComposite =
        Functor.whiskerRight α (schemeRes l) ≫ β) :
    compactRestriction k hSmall R hk fk M N α ≫
        compactRestriction l hSmall R hl fl N O β =
      compactRestriction (l ≫ k) hSmall R hkl fkl M O coeffComposite := by
  let : Etale ((original).map k) := hk
  let : Etale ((original).map l) := hl
  let : Etale ((original).map (l ≫ k)) := hkl
  let : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  let : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  let : T2Space (localizedSpaceFunctor.obj (space W)) := levelHausdorff W
  let ha := anEtale k hSmall hk
  let hb := anEtale l hSmall hl
  let hab := anEtale (l ≫ k) hSmall hkl
  let T := etaleRestriction.{0, 0, 1} ha liftedRing
  let S := etaleRestriction.{0, 0, 1} hb liftedRing
  let c := (EtaleSite.restrictionComp (ModuleCat.{1} liftedRing) hb ha hab
    ((anTower).map_comp l k)).hom
  let Δ := levelPullback k hSmall R hk fk
  let Δ' := levelPullback l hSmall R hl fl
  let Δ₀ := levelPullback (l ≫ k) hSmall R hkl fkl
  have hD := etaleCompactComplexRestriction_comp_of_eq.{0, 0, 1, w} hb ha liftedRing
    (pointField W).carrier (pointAxioms W) (cmChosenPointProjection_surjective (space W))
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U)
    (cmChosenPointProjection_surjective (space V)) (cmChosenPointProjection_surjective (space U))
    hab ((anTower).map_comp l k) (levelProper l fl) (levelProper k fk) (levelProper (l ≫ k) fkl)
  apply NatTrans.ext
  funext i
  let P := M.obj i
  let Q := (liftedCoefficients U).obj P
  let r₁ := (liftedRestriction k hSmall R hk).hom.app P
  let r₂ := (liftedRestriction l hSmall R hl).hom.app (N.obj i)
  let r₂' := (liftedRestriction l hSmall R hl).hom.app ((schemeRes k).obj P)
  let r₀ := (liftedRestriction (l ≫ k) hSmall R hkl).hom.app P
  let m₁ := (liftedCoefficients V).map (α.app i)
  let m₂ := (liftedCoefficients W).map (β.app i)
  let m₀ := (liftedCoefficients W).map (coeffComposite.app i)
  let m₂' := (liftedCoefficients W).map ((schemeRes l).map (α.app i))
  let d := (schemeComp k l).hom.app P
  let m := (liftedCoefficients W).map d
  have hL : (S.map r₁ ≫ r₂') ≫ m = c.app Q ≫ r₀ :=
    cmFieldAnalyticLiftedCoefficientRestrictionIso_comp D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal k hSmall R l hk hl hkl P
  have hCoeffNat : S.map m₁ ≫ r₂ = r₂' ≫ m₂' :=
    (liftedRestriction l hSmall R hl).hom.naturality (α.app i)
  have hi : d ≫ coeffComposite.app i = (schemeRes l).map (α.app i) ≫ β.app i :=
    congrArg (fun t => NatTrans.app t i) hc
  have hMap : m₂' ≫ m₂ = m ≫ m₀ := by
    simpa only [Functor.map_comp] using congrArg (liftedCoefficients W).map hi.symm
  let α' := r₁ ≫ m₁
  let β' := r₂ ≫ m₂
  let γ' := r₀ ≫ m₀
  have hCoe : S.map α' ≫ β' = c.app Q ≫ γ' := calc
    _ = S.map r₁ ≫ (S.map m₁ ≫ r₂) ≫ m₂ := by
      simp only [α', β', S.map_comp, Category.assoc]
    _ = (S.map r₁ ≫ r₂') ≫ (m₂' ≫ m₂) := by
      rw [hCoeffNat]
      simp only [Category.assoc]
    _ = _ := by
      rw [hMap, ← Category.assoc, hL, Category.assoc]
  let G := compactOn V
  let H := compactOn W
  let Q' := (liftedCoefficients V).obj (N.obj i)
  change (Δ.app Q ≫ G.map α') ≫ (Δ'.app Q' ≫ H.map β') =
    Δ₀.app Q ≫ H.map γ'
  have hNat : G.map α' ≫ Δ'.app Q' = Δ'.app (T.obj Q) ≫ H.map (S.map α') :=
    Δ'.naturality α'
  have hQ : Δ.app Q ≫ Δ'.app (T.obj Q) ≫ H.map (c.app Q) = Δ₀.app Q :=
    congrArg (fun t => NatTrans.app t Q) hD
  calc
    _ = Δ.app Q ≫ (G.map α' ≫ Δ'.app Q') ≫ H.map β' := by
      simp only [Category.assoc]
    _ = Δ.app Q ≫ Δ'.app (T.obj Q) ≫ H.map (S.map α' ≫ β') := by
      rw [hNat, H.map_comp (S.map α') β']
      simp only [Category.assoc]
    _ = (Δ.app Q ≫ Δ'.app (T.obj Q) ≫ H.map (c.app Q)) ≫ H.map γ' := by
      rw [hCoe, H.map_comp (c.app Q) γ']
      simp only [Category.assoc]
    _ = _ := by rw [hQ]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
