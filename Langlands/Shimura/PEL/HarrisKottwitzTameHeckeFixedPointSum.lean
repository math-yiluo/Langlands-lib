import Langlands.Shimura.PEL.HarrisKottwitzPlaceFixedPointRefinement

/-! # The multiplicity of the normal refinement of a tame Hecke correspondence -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open NumberField IsDedekindDomain IsLocalRing
open Langlands.Geometry Langlands.Shimura.Coefficients
open EtaleDerivedSections EtaleInverseImage EtaleCorrespondenceCoefficientRefinement
open EtaleFrobeniusCorrespondenceLefschetz

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisKottwitz

private theorem placeModelFixedPointSum_torsor_refinement_of_legs
    {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)
    {X C : Scheme.{u}}
    (fX : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    (fC : C ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    {Γ : Type u} [Group Γ] [Fintype Γ]
    (Q : Action C.Etale Γ) (hT : IsFiniteGeometricTorsor C Q)
    (fQ : Q.V.left ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    (hQ : Q.V.hom ≫ fC = fQ)
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {L : ℕᵒᵖ ⥤ ModuleSheaf X R} {a b : C ⟶ X}
    (ha : a ≫ fX = fC) (hb : b ≫ fX = fC)
    {a' b' : Q.V.left ⟶ X} (ha' : a' ≫ fX = fQ) (hb' : b' ≫ fX = fQ)
    (h₁ : Q.V.hom ≫ a = a') (h₂ : Q.V.hom ≫ b = b')
    (w : L ⋙ inverseImage b R ⟶ L ⋙ inverseImage a R) (j : ℕ)
    [Finite (fixedPoints (placeGeometricSpecialToResidueClosure v fX)
      (placeGeometricSpecialFibreMap v fX fQ a' ha')
      (placeGeometricSpecialFibreMap v fX fQ b' hb') (placeGeometricSpecialFrobenius v fX j))] :
    placeModelFixedPointSum v fX fQ a' b' ha' hb' K
        (whiskerLeft L (inverseImageCongr R h₂).inv ≫ refinedCoefficient Q.V.hom w ≫
          whiskerLeft L (inverseImageCongr R h₁).hom) j =
      Fintype.card Γ • placeModelFixedPointSum v fX fC a b ha hb K w j := by
  subst a' b'
  simpa only [inverseImageCongr_refl, Iso.refl_hom, Iso.refl_inv,
    Functor.whiskerLeft_id', Category.id_comp, Category.comp_id] using
    placeModelFixedPointSum_torsor_refinement v fX fC a b ha hb Q fQ hQ hT K w j

end Langlands.Shimura.PEL.HarrisKottwitz

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.CompactOpenLevel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
variable {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (v : Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]
variable (U : SmallTameLevel D p) (g : TameGroup D p)

local notation "W" => cmSmallTameHeckeLevel U g
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "models" => cmIntegralTraitTower hRep v
local notation "f[" X "]" => ((models).obj X).hom
local notation "a" => cmSmallTameHeckeLeft U g
local notation "b" => cmSmallTameHeckeRight U g
local notation "a'" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "b'" => incl ≫ b
local notation "leg[" t "]" => ((models).map t).left
local notation "geo[" t "]" => placeGeometricSpecialFibreMap v f[_] f[_] leg[t] (Over.w ((models).map t))

variable {R : Type} [CommRing R] {S : ℕᵒᵖ ⥤ ModuleSheaf ((models).obj U).left R}

local notation "I[" f "]" => inverseImage f R

omit [IsCMField F] in
private theorem integralTameHeckeRefinement_right :
    leg[incl] ≫ leg[b] = leg[b'] := by
  rw [Functor.map_comp, Over.comp_left]

/-- Pull back the integral Hecke coefficient map to the normal refinement,
using the ordinary forgetting and transporter legs at the refinement. -/
def cmIntegralTameHeckeRefinementCoefficient (w : S ⋙ I[leg[b]] ⟶ S ⋙ I[leg[a]]) :
    S ⋙ I[leg[b']] ⟶ S ⋙ I[leg[a']] :=
  whiskerLeft S (inverseImageCongr R (integralTameHeckeRefinement_right hRep v U g)).inv ≫
    refinedCoefficient leg[incl] w ≫
    whiskerLeft S (inverseImageCongr R (cmIntegralTameHeckeRefinement_left hRep v U g)).hom

variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ X : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality compatibility h torsionFiniteEtale X.obj)

local notation "wide" X:arg => Kp.smallProductLevelFunctor.obj X
local notation "Γ" => SmallCMResidualGroup D (wide W) (wide V)

private local instance : ((wide V).obj.subgroup.subgroupOf (wide W).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

include hEtale dualityNaturality existence geometry hGen q hRigid in
/-- The fixed-point sum on the normal refinement is the fixed-point sum on the
tame Hecke intersection multiplied by the index in the ordinary Hecke convention. -/
theorem cmIntegralTameHeckeFixedPointSum_refinement
    (K : Type) [Field K] [Algebra R K] (w : S ⋙ I[leg[b]] ⟶ S ⋙ I[leg[a]]) (j : ℕ)
    [Finite (fixedPoints (placeGeometricSpecialToResidueClosure v f[U])
      geo[a'] geo[b'] (placeGeometricSpecialFrobenius v f[U] j))] :
    placeModelFixedPointSum v f[U] f[V] leg[a'] leg[b']
        (Over.w ((models).map a')) (Over.w ((models).map b')) K
        (cmIntegralTameHeckeRefinementCoefficient hRep v U g w) j =
      (inverseOpposite (wide V).obj).subgroup.relIndex
        (heckeLevel (inverseOpposite (wide U).obj) (inverseOpposite (wide U).obj)
          (smallCMArrowElement D (Kp.smallProductLevelFunctor.map b'))).subgroup •
        placeModelFixedPointSum v f[U] f[W] leg[a] leg[b]
          (Over.w ((models).map a)) (Over.w ((models).map b)) K w j := by
  let := smallCMResidualGroup_finite D (wide W) (wide V)
  let := Fintype.ofFinite Γ
  let Q := cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality existence geometry hGen q
    hRigid (cmSmallTameHeckeRefinement_le U g)
  have hQ : IsFiniteGeometricTorsor ((models).obj W).left Q :=
    cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v Kp
      dualityNaturality existence geometry hGen q hRigid (cmSmallTameHeckeRefinement_le U g)
  rw [← cmSmallTameHeckeRefinement_card U g Kp]
  exact placeModelFixedPointSum_torsor_refinement_of_legs v f[U] f[W]
    Q hQ f[V] (Over.w ((models).map incl)) K
    (Over.w ((models).map a)) (Over.w ((models).map b))
    (Over.w ((models).map a')) (Over.w ((models).map b'))
    (cmIntegralTameHeckeRefinement_left hRep v U g)
    (integralTameHeckeRefinement_right hRep v U g) w j

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
