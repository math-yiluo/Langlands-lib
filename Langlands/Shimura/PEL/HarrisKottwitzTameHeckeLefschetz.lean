import Langlands.Shimura.PEL.HarrisKottwitzNormalFixedPointComparison
import Langlands.Shimura.PEL.HarrisKottwitzTameHeckePointCount

/-! # The Lefschetz number of one tame double coset -/

noncomputable section

universe wS wR wBU wBV wBR

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open NumberField Opposite
open Langlands.GaloisRepresentation Langlands.Shimura.DecompositionGroupAction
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

open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

variable (g : TameGroup D p)
variable (hProper : IntegralDivisionProperStatement Dat P hAway compatibility)
variable (hdiv : D.IsDivision) (hℓ : ℓ.1 ≠ rationalPrimePlace p)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "V" => cmSmallTameHeckeRefinement U g

local notation "normalLeft" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le_base U g)
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "normalRight" => incl ≫ translate
local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "schemes" => cmSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "models" => cmIntegralTraitTower hRep (w).1
local notation "M" B:arg => cmIntegralTraitCoefficientModel ρ hRep hEtale (w) Kp
  dualityNaturality existence geometry hGen q hRigid ℓ B hProper hdiv hℓ
local notation "forgetModel" => ((models).map (normalLeft)).left
local notation "translateModel" => ((models).map (normalRight)).left
local notation "genericInclusion" B:arg => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q B
local notation "Oλ" => CoefficientIntegers lam.1
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "α" => (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent)

local notation "Z" => cmSmallTameHeckeLevel U g
local notation "b" => Kp.smallProductLevelFunctor.map (normalRight)
local notation "e" => cmHarrisLatticeExponent D ρ ℓ.1 (inclusion)
local notation "he" => cmHarrisLatticeScaled_exponent D ρ ℓ.1 (inclusion)
local notation "scaledRight" => cmScaledLevelLeast D ρ ℓ.1 b
local notation "β" => (m ^ e * m ^ (cmHarrisLatticeExponent D ρ ℓ.1 b - 0))
local notation "d" => (inverseOpposite (wide V).obj).subgroup.relIndex
  (heckeLevel (inverseOpposite (wide U).obj) (inverseOpposite (wide U).obj)
    (smallCMArrowElement D b)).subgroup
local notation "Λ" => FiniteCompletion K lam.1
local notation "fU" => ((models).obj U).hom
local notation "fV" => ((models).obj V).hom
local notation "ha₀" => Over.w ((models).map (normalLeft))
local notation "hb₀" => Over.w ((models).map (normalRight))
local notation "geoA" => placeGeometricSpecialFibreMap (w).1 fU fV forgetModel ha₀
local notation "geoB" => placeGeometricSpecialFibreMap (w).1 fU fV translateModel hb₀
local notation "pointCount" => cmHarrisTameHeckePointCount Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g

private local instance : ((wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

local notation "DeckGroup" => SmallCMResidualGroup D (wide U) (wide V)

private local instance : Fintype DeckGroup :=
  letI := smallCMResidualGroup_finite D (wide U) (wide V)
  Fintype.ofFinite DeckGroup

local notation "deck" => cmIntegralTraitNormalDeck hRep (w).1 Kp
  (cmSmallTameHeckeRefinement_le_base U g)

private theorem normalForgetSquare :
    genericInclusion V ≫ forgetModel = (schemes).map (inclusion) ≫ genericInclusion U := by
  have hs := cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalLeft)
  change genericInclusion V ≫ forgetModel =
    (schemes).map (Kp.smallProductLevelFunctor.map (normalLeft)) ≫ genericInclusion U at hs
  rwa [cmSmallTameInclusion_product] at hs

include hRigid in
private theorem normalDeckSquare (γ : (wide U).obj.subgroup) :
    genericInclusion V ≫ deck (QuotientGroup.mk γ) =
      (schemes).map (smallCMNormalInverseArrow D (wide U) (wide V) hVU γ) ≫ genericInclusion V := by
  rw [cmIntegralTraitNormalDeck_generic hRep (w).1 Kp dualityNaturality existence geometry
    hGen q hRigid (cmSmallTameHeckeRefinement_le_base U g)]
  rfl

omit [IsCMField F] in
private theorem refinementIndex_ne_zero : d ≠ 0 := by
  let : ((wide V).obj.subgroup.subgroupOf (wide Z).obj.subgroup).Normal :=
    smallProductLevel_normal Kp
  let := smallCMResidualGroup_finite D (wide Z) (wide V)
  let := Fintype.ofFinite (SmallCMResidualGroup D (wide Z) (wide V))
  rw [← cmSmallTameHeckeRefinement_card U g Kp]
  exact Fintype.card_ne_zero

private theorem normalizeWeightedLefschetz {k : Type} [Field k] [CharZero k]
    (x y : k) (a c index : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hd : index ≠ 0)
    (h : a • (c • x) = c • (index • (y * (a : k)))) :
    (index : k)⁻¹ * x = y := by
  simp only [nsmul_eq_mul] at h
  have heq : ((a : k) * c) * x = ((a : k) * c) * ((index : k) * y) := by
    calc
      _ = (a : k) * ((c : k) * x) := mul_assoc ..
      _ = (c : k) * ((index : k) * (y * (a : k))) := h
      _ = _ := by ring
  have hx := mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hc)) heq
  rw [hx, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), one_mul]

local notation "Xbar" B:arg => (cmGeometricSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q).obj B
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
variable [∀ B : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar B) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

local notation "normalTrace(" i ", " j ")" => cmHarrisNormalLefschetzGenericTrace D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q (w).1 ρ ℓ.1 existence geometry hRigid (wide U) (wide V) hVU e he scaledRight lam i j
local notation "normalNumber" j:arg =>
  (∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val * normalTrace(i.val, j))

/-- The alternating generic Hecke–Frobenius trace computed at the normal
refinement, divided by its index in the tame Hecke intersection. -/
def cmHarrisTameHeckeLefschetzNumber (j : ℕ) : Λ := (d : Λ)⁻¹ * normalNumber j

local notation "lefNumber" => cmHarrisTameHeckeLefschetzNumber (P := P) Kp v dualityNaturality
  existence geometry q hRigid U ρ ℓ lam g

variable [HasDerivedCategory.{wBU} (ModuleSheaf (placeGeometricSpecialFibre (w).1 (M U).model.hom) Oλ)]
  [HasDerivedCategory.{wBV} (ModuleSheaf (placeGeometricSpecialFibre (w).1 (M V).model.hom) Oλ)]
  [HasDerivedCategory.{wBR} (ModuleCat.{0} Oλ)]

include hProper hdiv hℓ in
/-- The normalized alternating trace of one tame double coset equals its
normalized point count at the original place. -/
theorem cmHarrisTameHeckeLefschetzNumber_eq_pointCount
    (B : FrobeniusCorrespondenceLefschetzStatement.{0, wBU, wBV, wBR})
    (hA : ∀ x : A, x ≠ 0 → IsUnit x) (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (j : ℕ) (hj : 0 < j) : lefNumber j = pointCount j := by
  let : Etale forgetModel := (cmIntegralTraitTower_finiteEtale hRep (w).1 hEtale (normalLeft)).2
  let : IsFinite forgetModel := (cmIntegralTraitTower_finiteEtale hRep (w).1 hEtale (normalLeft)).1
  let : Etale translateModel := (cmIntegralTraitTower_finiteEtale hRep (w).1 hEtale (normalRight)).2
  let : IsFinite translateModel := (cmIntegralTraitTower_finiteEtale hRep (w).1 hEtale (normalRight)).1
  have ha := normalForgetSquare Kp hRep v dualityNaturality existence geometry hGen q U g
  have hb := cmIntegralTraitGenericInclusion_naturality hRep (w).1 Kp dualityNaturality
    existence geometry hGen q (normalRight)
  have hdeck := cmIntegralTraitNormalDeck_over_cover hRep (w).1 Kp dualityNaturality existence
    geometry hGen q hRigid (cmSmallTameHeckeRefinement_le_base U g)
  have hdeckg := normalDeckSquare Kp hRep v dualityNaturality existence geometry hGen q hRigid U g
  obtain ⟨π, r, hπ, hr, hAssoc⟩ := exists_harrisUniformizerExponent lam
  obtain ⟨hFin, hLf⟩ := cmHarrisNormalLefschetzFormula D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q (w).1 ρ ℓ.1
    existence geometry hRigid (wide U) (wide V) hVU e he (M U) (M V) forgetModel ha₀ ha
    deck hdeck hdeckg scaledRight translateModel hb₀ hb lam B hA hn (p₀ := p) hℓ hπ hr hAssoc j hj
  let : Finite (fixedPoints (placeGeometricSpecialToResidueClosure (w).1 fU) geoA geoB
    (placeGeometricSpecialFrobenius (w).1 fU j)) := hFin
  have hRestrict := cmHarrisNormalLefschetzFixedPointSum_eq_placeModelFixedPointSum D C
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability P.square P.universality dualityNaturality P.polarizationBaseChange compatibility
    h torsionFiniteEtale q (w).1 ρ ℓ.1 existence geometry hRigid (wide U) (wide V) hVU e he
    (M U) (M V) forgetModel ha₀ ha deck hdeck hdeckg scaledRight translateModel hb₀ hb lam π j
  have hCompare := cmHarrisNormalLefschetzModelFixedPointSum_eq Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g hProper hdiv hℓ e he scaledRight rfl hπ j
  have hRefine := cmHarrisPointCountHeckeConjugateRefinementSum_eq Kp hRep hEtale v
    dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g j
  have hNormal : β • normalNumber j = _ := hLf.trans hRestrict
  have hSc : ((α : ℕ) : Λ) = (hecke).transportScalar := Nat.cast_pow ..
  have hWeighted : α • (β • normalNumber j) = β • (d • (pointCount j * ((α : ℕ) : Λ))) :=
    (congrArg (α • ·) hNormal).trans (hCompare.trans
      (congrArg (β • ·) (hRefine.trans
        (congrArg (fun scalar : Λ => d • (pointCount j * scalar)) hSc.symm))))
  let : CharZero Λ := Algebra.charZero_of_charZero K Λ
  have hα : α ≠ 0 := pow_ne_zero _ (CompletionPadic.residuePrime_fact ℓ.1).1.ne_zero
  have hβ : β ≠ 0 := mul_ne_zero (pow_ne_zero _ (harrisCoefficientPrime_ne_zero ℓ.1))
    (pow_ne_zero _ (harrisCoefficientPrime_ne_zero ℓ.1))
  exact normalizeWeightedLefschetz _ _ α β d hα hβ (refinementIndex_ne_zero Kp U g) hWeighted

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
