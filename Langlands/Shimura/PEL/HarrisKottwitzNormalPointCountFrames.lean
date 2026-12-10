import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeConjugateEvaluation
import Langlands.Geometry.EtaleInverseImageCoherence

/-! # Point-count Hecke evaluation in the projected normal frames -/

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

variable (g : TameGroup D p) (r : ℕᵒᵖ)

local notation "w" => placeConj (E := E) (rationalPrimePlace p) v
private local instance : (w).1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := (w).2
private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" V:arg => Kp.smallProductLevelFunctor.obj V
local notation "Z" => cmSmallTameHeckeLevel U g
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
local notation "j" => cmIntegralTraitGenericInclusion hRep (w).1 Kp
  dualityNaturality existence geometry hGen q U
local notation "Oλ" => CoefficientIntegers lam.1
local notation "I[" l "]" => inverseImage l Oλ
local notation "genZ" => (schemes).obj (wide V)
local notation "genX" => (schemes).obj (wide U)
local notation "incl" => cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g)
local notation "forget" => cmSmallTameHeckeLeft U g
local notation "translate" => cmSmallTameHeckeRight U g
local notation "leg" c:arg => (schemes).map (Kp.smallProductLevelFunctor.map (incl ≫ c))
local notation "λcover" =>
  (cmIntegralTraitLambdaCovers Kp hRep hEtale (w).1 dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam).action (op k)
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "hecke" => cmHarrisPointCountHeckeCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g v
local notation "M" => (coeff).modules.action r
local notation "λgeneric" => (etaleTorsorPullbackFunctor j _).obj (λcover)
local notation "λsheaf" => (I[j]).obj ((etaleAssociatedFunctor _ (λcover)).obj (M))
local notation "transport" => cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam g
  (CompletionPadic.residuePrime ℓ.1 ^ (hecke).scaleExponent) (hecke).preservesLattice k
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology genZ) (ModuleCat.{0} Oλ)
local notation "conjugateCoeff" => cmHarrisPointCountHeckeConjugateGenericCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r
local notation "frameFirst" => cmHarrisPointCountHeckeConjugateFrameCoordinate Kp hRep hEtale v
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r
local notation "evaluate" l:arg b:arg =>
  ((I[l]).map ((inverseImageConstantAssociatedMap j Oλ (λcover)).app (M))).hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation l (λgeneric) (M) b

/-- Express the conjugate-place generic coefficient using equal normal-refinement legs. -/
def cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs
    {l₁ l₂ : genZ ⟶ genX} (h₁ : leg forget = l₁) (h₂ : leg translate = l₂) :
    (I[l₂]).obj (λsheaf) ⟶ (I[l₁]).obj (λsheaf) :=
  ((inverseImageCongr Oλ h₂).app (λsheaf)).inv ≫ (conjugateCoeff) ≫
    ((inverseImageCongr Oλ h₁).app (λsheaf)).hom

local notation "coefficientAtLegs" => cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs
  Kp hRep hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r

private theorem coefficientAtLegs_refl :
    coefficientAtLegs (rfl : leg forget = leg forget) (rfl : leg translate = leg translate) =
      conjugateCoeff := by
  unfold cmHarrisPointCountHeckeConjugateGenericCoefficientAtLegs
  rw [inverseImageCongr_refl, inverseImageCongr_refl]
  change 𝟙 _ ≫ (conjugateCoeff) ≫ 𝟙 _ = conjugateCoeff
  rw [Category.id_comp, Category.comp_id]

local notation "λlevel" => cmHarrisTameLambdaLevel Kp U ρ ℓ lam k
local notation "leftFine" => cmSmallTameHeckeLeft (λlevel) g
local notation "rightFine" => cmSmallTameHeckeRight (λlevel) g

section Chart

variable {T : SmallCMLevel D} (hTN : T.obj.subgroup ≤ (wide N).obj.subgroup)
variable (hTV : T.obj.subgroup ≤ (wide V).obj.subgroup)
variable {Q : (genZ).Etale} (b : Q ⟶ cover hTV)
local notation "B" => cmHarrisPointCountHeckeRefinementChart Kp hRep v dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
local notation "frameLift" a:arg => cmHarrisPointCountHeckeFrameLift Kp hRep hEtale
  dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g v r a

set_option maxHeartbeats 2600000 in
private theorem sectionEvaluation_atLegs
    {l₁ l₂ : genZ ⟶ genX} (h₁ : leg forget = l₁) (h₂ : leg translate = l₂)
    (s₁ : Q ⟶ (etaleObjectPullback l₁).obj (λgeneric).V)
    (s₂ : Q ⟶ (etaleObjectPullback l₂).obj (λgeneric).V)
    (hs₁ : frameFirst l₁ s₁ = (B).hom ≫ frameLift leftFine)
    (hs₂ : frameFirst l₂ s₂ = (B).hom ≫ frameLift rightFine) :
    (coefficientAtLegs h₁ h₂).hom.app (op Q) ≫ evaluate l₁ s₁ =
      (evaluate l₂ s₂) ≫ ((Const).map transport).hom.app (op Q) := by
  subst l₁
  subst l₂
  rw [coefficientAtLegs_refl]
  exact cmHarrisPointCountHeckeConjugateGenericCoefficient_sectionEvaluation Kp hRep
    hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r hTN hTV b
    s₁ s₂ hs₁ hs₂

end Chart

local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "transporter" => Kp.smallProductLevelFunctor.map (incl ≫ translate)

private theorem forgetLeg :
    leg forget = (schemes).map (inclusion) := by
  rw [cmSmallTameHeckeRefinement_left, cmSmallTameInclusion_product]

variable (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ.1 (inclusion) e)
variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hf : f.hom = transporter)

local notation "reverse" => cmScaledInclusion D ρ ℓ.1 hVU e e he
local notation "forgetGen" => (schemes).map (inclusion)
local notation "translateGen" => (schemes).map f.hom
local notation "forgetEq" =>
  forgetLeg (P := P) Kp dualityNaturality q U g
local notation "translateEq" => congrArg (schemes).map hf.symm

/-- The point-count coefficient on the generic legs of the scaled normal transporter and
the normal forgetting map. -/
def cmHarrisPointCountHeckeNormalGenericCoefficient :
    (I[translateGen]).obj (λsheaf) ⟶ (I[forgetGen]).obj (λsheaf) :=
  coefficientAtLegs (forgetEq) (translateEq)

local notation "normalCoeff" => cmHarrisPointCountHeckeNormalGenericCoefficient Kp hRep
  hEtale v dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam g r f hf
local notation "hTF" => cmHarrisNormalLefschetzFrameLevel_le_forward D ρ ℓ.1 hVU e he f k (wide N)
local notation "hTR" => cmHarrisNormalLefschetzFrameLevel_le_reverse D ρ ℓ.1 hVU e he f k (wide N)
local notation "hTN" => cmHarrisNormalLefschetzFrameLevel_le_additional D ρ ℓ.1 hVU e he f k (wide N)
local notation "hTV" => (hTF).trans (cmScaledTransportLevel_le D ℓ.1 ρ f k k)
local notation "sourceLift" a:arg ha:arg => cmHarrisTransportFrameLambdaLift Kp hRep
  hEtale (w) dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam a k ha b

variable {Q : (genZ).Etale} (b : Q ⟶ cover hTV)

omit [IsCMField F] in
private theorem leftFine_element :
    (Kp.smallProductLevelFunctor.map (leftFine)).hom.element = (reverse).hom.hom.element := by
  let split := cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
  change split.symm (1, 1) = 1
  exact map_one split.symm

include hf in
omit [IsCMField F] in
private theorem rightFine_element :
    (Kp.smallProductLevelFunctor.map (rightFine)).hom.element = f.hom.hom.element := by
  rw [hf]
  let split := cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
  change split.symm (1, g) = split.symm (1, 1 * g)
  rw [one_mul]

set_option maxHeartbeats 2600000 in
/-- The point-count Hecke map acts by its scaled lattice map in the projected
frames on the common refinement of the two normal transport covers. -/
theorem cmHarrisPointCountHeckeNormalGenericCoefficient_sectionEvaluation :
    (normalCoeff).hom.app (op Q) ≫ evaluate forgetGen (sourceLift (reverse) hTR) =
      evaluate translateGen (sourceLift f hTF) ≫ ((Const).map transport).hom.app (op Q) := by
  have hl := cmHarrisPointCountHeckeGenericFrameLift_fst Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r (reverse) hTR b hTN leftFine forget
    (cmHarrisPointCountHeckeLeftFrameSquare Kp U ρ ℓ lam g r)
    (leftFine_element Kp U ρ ℓ lam g r e he)
  have hr := cmHarrisPointCountHeckeGenericFrameLift_fst Kp hRep hEtale v dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam g r f hTF b hTN rightFine translate
    (cmHarrisPointCountHeckeRightFrameSquare Kp U ρ ℓ lam g r)
    (rightFine_element Kp U ρ ℓ lam g r f hf)
  let s₁ := sourceLift (reverse) hTR
  let s₂ := sourceLift f hTF
  change frameFirst forgetGen s₁ = _ at hl
  change frameFirst translateGen s₂ = _ at hr
  have h := sectionEvaluation_atLegs Kp hRep hEtale v dualityNaturality existence geometry hGen q
    hRigid U ρ ℓ lam g r hTN hTV b forgetEq translateEq s₁ s₂ hl hr
  exact h

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
