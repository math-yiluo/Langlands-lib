import Langlands.Shimura.Coefficients.EtaleScalarProjectionFramePasting
import Langlands.Shimura.PEL.HarrisKottwitzNormalLambdaFrameEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzNormalPointCountFrames
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaFrameTransport

/-! # Single-place projection of the normal generic coefficient -/
noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)

variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)

variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

open Langlands.Geometry.EtaleCohomologyAction

variable (g : TameGroup D p) (r : ℕᵒᵖ)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "N" => cmHarrisPointCountHeckeFrameLevel Kp U ρ ℓ lam g r
local notation "k" => (r.unop + 1)
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "cover" => cmHarrisNormalLefschetzFrameCover D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q existence geometry hRigid
local notation "Oλ" => CoefficientIntegers lam.1
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "fullLevel" j:arg =>
  cmHarrisTameCoefficientLevel Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) j

private local instance (j : ℕ) :
    ((fullLevel j).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) j

local notation "genZ" => (schemes).obj (wide V)
local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "transporter" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g) ≫
  cmSmallTameHeckeRight U g
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "a" => (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent)
local notation "tameMap" =>
  cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g a (hecke).preservesLattice k

variable (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ.1 (inclusion) e)
variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map (transporter))

local notation "reverse" => cmScaledInclusion D ρ ℓ.1 hVU e e he
local notation "forgetGen" => (schemes).map (inclusion)
local notation "translateGen" => (schemes).map f.hom
local notation "β" => (m ^ e * m ^ (t - s))
local notation "normalTorsion" =>
  cmHarrisNormalLefschetzTorsionCoefficient D ρ ℓ.1 (wide U) (wide V) hVU e f k
local notation "normalCoeff" => cmHarrisNormalLefschetzGenericCoefficient D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q ρ ℓ.1 existence geometry hRigid (wide U) (wide V) hVU e he f (op k)
local notation "pointCoeff" => cmHarrisPointCountHeckeNormalGenericCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r f hf
local notation "projection" hπ:max => cmIntegralTraitTameLambdaGenericProjection Kp
  hRep hEtale (w) dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam
  hProper hdiv hℓ hπ r
local notation "extZ" => sheafExtendScalars ev genZ

/-- Pull back the single-place quotient on the conjugate trait to a generic
correspondence leg out of the normal refinement. -/
def cmHarrisNormalLefschetzLambdaLegProjection
    (d : genZ ⟶ (schemes).obj (wide U)) {π : Oλ} (hπ : Irreducible π) :=
  inverseImageScalarProjection ev d (projection hπ)

local notation "P[" d "," hπ "]" => inverseImageScalarProjection ev d (projection hπ)
local notation "quotient" hπ:max => (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k).hom
local notation "ext" => ModuleCat.extendScalars.{0, 0, 0} ev
local notation "hTF" => cmHarrisNormalLefschetzFrameLevel_le_forward D ρ ℓ.1 hVU e he f k (wide N)
local notation "hTR" => cmHarrisNormalLefschetzFrameLevel_le_reverse D ρ ℓ.1 hVU e he f k (wide N)
local notation "hTV" => (hTF).trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)

include hf in
private theorem weightedStageProjection {π : Oλ} (hπ : Irreducible π) :
    a • ((ext).map (normalTorsion) ≫ quotient hπ) =
      β • (quotient hπ ≫ tameMap) := by
  let Λ := (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).carrier
  have hg : (transporter).hom.element = g := by
    change 1 * g = g
    exact one_mul g
  let ha (x : Λ) : a • tameLambdaAction D ρ ℓ lam (transporter).hom.element x.1 ∈ Λ := by
    rw [hg]
    exact (hecke).preservesLattice x
  have ht (g₀ : TameGroup D p) (hg₀ : g₀ = g)
      (ha₀ : ∀ x : Λ, a • tameLambdaAction D ρ ℓ lam g₀ x.1 ∈ Λ) :
      cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g₀ a ha₀ k = tameMap := by
    subst g₀
    rfl
  have hq := cmHarrisNormalLefschetzTorsionCoefficient_project_clearScalars Kp U ρ ℓ lam
    (transporter) f hf hVU hπ e k a ha
  rw [ht _ hg ha] at hq
  exact hq

set_option maxHeartbeats 4200000 in
/-- The generic scalar projection on the conjugate trait compares the weighted normal
coefficient with the point-count Hecke coefficient after clearing their weights. -/
theorem cmHarrisNormalLefschetzGenericCoefficient_projection {π : Oλ} (hπ : Irreducible π) :
    a • ((extZ).map (normalCoeff) ≫ P[forgetGen,hπ]) =
      β • (P[translateGen,hπ] ≫ pointCoeff) := by
  have hY := cmHarrisNormalLefschetzFrameCover_coversTop D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
    existence geometry hRigid hTV
  apply scalarProjection_intertwine_of_cover_charts ev (normalCoeff) (pointCoeff)
    P[forgetGen,hπ] P[translateGen,hπ] (quotient hπ) (normalTorsion) (tameMap) a β
    (weightedStageProjection Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid
      U ρ ℓ lam g r e f hf hπ) hY
  intro Q i b
  let frame := cmHarrisNormalLefschetzFrame D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q ρ ℓ.1
    existence geometry hRigid hVU e he f k hTF hTR b
  have hfull := cmHarrisNormalLefschetzGenericCoefficient_sectionEvaluation D C P.preservation
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
    P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
    ρ ℓ.1 existence geometry hRigid (wide U) (wide V) hVU e he f k frame
  have hlocal := cmHarrisPointCountHeckeNormalGenericCoefficient_sectionEvaluation Kp
    hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r e he f hf b
  have hp₁ := cmIntegralTraitTameLambdaGenericProjection_transportSectionEvaluation Kp
    hRep hEtale (w) dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (reverse)
    hProper hdiv hℓ r hπ hTR b
  have hp₂ := cmIntegralTraitTameLambdaGenericProjection_transportSectionEvaluation Kp
    hRep hEtale (w) dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam f
    hProper hdiv hℓ r hπ hTF b
  have hIso := cmHarrisTransportFrameLambdaSectionEvaluation_isIso Kp hRep hEtale (w)
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam (reverse) k hTR b
  exact ⟨_, _, _, _, hIso, hp₁, hp₂, hfull, hlocal⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
