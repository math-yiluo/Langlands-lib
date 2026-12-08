import Langlands.Shimura.PEL.HarrisKottwitzClosedFibreMaps
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTraitTorsor
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeRefinement

/-! # The normal cover of a tame Hecke intersection on the special fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisKottwitz

/-- Passing to the closed fibre preserves composition of maps over the place trait. -/
theorem placeClosedFibreMap_comp {F : Type u} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) {X Y Z : Scheme.{u}}
    (fX : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    (fY : Y ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    (fZ : Z ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
    (a : Y ⟶ X) (ha : a ≫ fX = fY) (b : Z ⟶ Y) (hb : b ≫ fY = fZ) :
    placeClosedFibreMap v fY fZ b hb ≫ placeClosedFibreMap v fX fY a ha =
      placeClosedFibreMap v fX fZ (b ≫ a) (by rw [Category.assoc, ha, hb]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, placeClosedFibreMap_fst, placeClosedFibreMap_fst_assoc]
  · change (_ ≫ _) ≫ placeClosedFibreStructure v fX =
      _ ≫ placeClosedFibreStructure v fX
    rw [Category.assoc, placeClosedFibreMap_structure, placeClosedFibreMap_structure,
      placeClosedFibreMap_structure]

end Langlands.Shimura.PEL.HarrisKottwitz

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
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
local notation "fibre[" X "]" => placeGeometricSpecialFibre v f[X]
local notation "a" => cmSmallTameHeckeLeft U g
local notation "b" => cmSmallTameHeckeRight U g
local notation "a'" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "b'" => incl ≫ b

omit [IsCMField F] in
/-- The first leg on the place model factors through the tame Hecke intersection. -/
theorem cmIntegralTameHeckeRefinement_left :
    ((models).map incl).left ≫ ((models).map a).left = ((models).map a').left := by
  rw [← Over.comp_left, ← Functor.map_comp, cmSmallTameHeckeRefinement_left]

local notation "geo[" t "]" =>
  placeGeometricSpecialFibreMap v f[_] f[_] ((models).map t).left (Over.w ((models).map t))
local notation "closed[" t "]" =>
  placeClosedFibreMap v f[_] f[_] ((models).map t).left (Over.w ((models).map t))

omit [IsCMField F] in
/-- The first leg on the closed fibre factors through the tame Hecke intersection. -/
theorem cmIntegralTameHeckeRefinement_closedLeft :
    closed[incl] ≫ closed[a] = closed[a'] := by
  rw [placeClosedFibreMap_comp]
  congr 1
  exact cmIntegralTameHeckeRefinement_left hRep v U g

omit [IsCMField F] in
/-- The second leg on the closed fibre factors through the tame Hecke intersection. -/
theorem cmIntegralTameHeckeRefinement_closedRight :
    closed[incl] ≫ closed[b] = closed[b'] := by
  rw [placeClosedFibreMap_comp]
  congr 1
  rw [Functor.map_comp, Over.comp_left]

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

local notation "Q" => cmIntegralTraitNormalTorsor hRep hEtale v Kp dualityNaturality
  existence geometry hGen q hRigid (cmSmallTameHeckeRefinement_le U g)

/-- The cover of the Hecke intersection by the normal refinement on the geometric special fibre. -/
def cmTameHeckeSpecialRefinement :
    Action (fibre[W]).Etale Γ :=
  placeSpecialAction v f[W] Q f[V] (Over.w ((models).map incl))

local notation "R" => cmTameHeckeSpecialRefinement hRep v U g hEtale Kp dualityNaturality
  existence geometry hGen q hRigid

/-- Every geometric point of the intersection has a free transitive set of lifts. -/
theorem cmTameHeckeSpecialRefinement_isFiniteGeometricTorsor :
    IsFiniteGeometricTorsor (fibre[W]) R :=
  placeSpecialAction_isFiniteGeometricTorsor v f[W] Q f[V] (Over.w ((models).map incl))
    (cmIntegralTraitNormalTorsor_isFiniteGeometricTorsor hRep hEtale v Kp dualityNaturality
      existence geometry hGen q hRigid (cmSmallTameHeckeRefinement_le U g))

/-- The geometric first leg is the pullback of the forgetting leg at the intersection. -/
theorem cmTameHeckeSpecialRefinement_left :
    (R).V.hom ≫ geo[a] = geo[a'] :=
  placeGeometricSpecialFibreMap_comp v f[U] f[W] _ _ f[V] _ _ _ _
    (cmIntegralTameHeckeRefinement_left hRep v U g)

/-- The geometric second leg is the pullback of the transporter leg at the intersection. -/
theorem cmTameHeckeSpecialRefinement_right :
    (R).V.hom ≫ geo[b] = geo[b'] :=
  placeGeometricSpecialFibreMap_comp v f[U] f[W] _ _ f[V] _ _ _ _ (by
    change ((models).map incl).left ≫ ((models).map b).left = ((models).map b').left
    rw [Functor.map_comp, Over.comp_left])

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
