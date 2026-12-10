import Langlands.Shimura.PEL.HarrisKottwitzTameHeckeLefschetz
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace

/-! # The tame Lefschetz number as a Hecke trace -/

noncomputable section

universe wS wR

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.CategoryTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GaloisRepresentation Langlands.Geometry.EtaleDerivedSections
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.Coefficients Langlands.Shimura.DecompositionGroupAction
open Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame (trace_baseChange_of_field)
open Langlands.Shimura.SmallLevelGaloisTower
open scoped TensorProduct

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
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : Global.FinitePlace ℚ) (lam : FinitePlacesAbove K ℓ)

local notation "Xbar" B:arg => (cmGeometricSchemeTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q).obj B
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
variable [∀ B : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar B) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

local notation "Λ" => FiniteCompletion K lam.1
local notation "Hlev" i:arg => cmHarrisLambdaLevelCohomology D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q ℓ ρ
  existence geometry hRigid lam i
local notation "hHlev" i:arg => isLevelTrivial_cmHarrisLambdaLevelCohomology D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q ℓ ρ existence geometry hRigid lam i
local notation "extendedTower" i:arg => cmHarrisLambdaTowerExtendScalars D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q ℓ ρ existence geometry hRigid lam i Λ
local notation "towerTrace(" B ", " i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ρ existence geometry hRigid B ℓ lam i s c γ

private theorem fixedVectorComparison (i : ℕ) : TowerFixedVectorComparison (Hlev i) :=
  cmHarrisLambdaTowerFixedVectorComparison_of_normalInvariants D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ℓ ρ existence geometry hRigid lam i
    (cmHarrisLambdaNormalInvariants D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
      q ℓ ρ existence geometry hRigid lam i)

private theorem trace_levelHecke_eq_singleton (i : ℕ) (B : SmallCMLevel D)
    (hfix : TowerFixedVectorComparison (Hlev i))
    (x : D.rationalInvolution.FiniteAdelicPoints) (γ : Field.absoluteGaloisGroup F) :
    LinearMap.trace Λ _ ((levelHeckeOperator (Hlev i) (hHlev i) hfix B B x).comp
        (((Hlev i).obj (op B)).ρ γ).asHom.hom) =
      towerTrace(B, i, {x}, (fun _ => 1), γ) := by
  let H := (Hlev i).obj (op B)
  let T := levelHeckeOperator (Hlev i) (hHlev i) hfix B B x
  let gal := (H.ρ γ).asHom.hom
  let J := inverseOpposite B.obj
  let baseTower := towerAction (Hlev i) (hHlev i)
  let leg := towerFixedLegEquiv (Hlev i) (hHlev i) hfix B
  let eGal := cmHarrisLambdaTowerExtendScalarsFixedVectorsIso D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ℓ ρ existence geometry hRigid lam i Λ hfix B
  let e : (Λ ⊗[Λ] H.V) ≃ₗ[Λ] fixedVectors (extendedTower i).V.representation J.subgroup :=
    ((Action.forget (ModuleCat Λ) (Field.absoluteGaloisGroup F)).mapIso eGal).toLinearEquiv
  let eBase := LevelHecke.fixedVectorsBaseChangeEquiv Λ baseTower.V.representation
    baseTower.V.isSmooth J.subgroup
  have he (t : Λ ⊗[Λ] H.V) : e t = eBase (leg.baseChange Λ Λ _ _ t) := by
    apply Subtype.ext
    rfl
  have hLeg : leg.toLinearMap.comp T =
      (heckeOperator baseTower.V.representation J J x).comp leg.toLinearMap :=
    LinearMap.ext (towerFixedLegEquiv_levelHeckeOperator (Hlev i) (hHlev i) hfix B B x)
  have hLegBase (t : Λ ⊗[Λ] H.V) :
      leg.baseChange Λ Λ _ _ (T.baseChange Λ t) =
        (heckeOperator baseTower.V.representation J J x).baseChange Λ
          (leg.baseChange Λ Λ _ _ t) := by
    have ht := congrArg (LinearMap.baseChange Λ) hLeg
    simp only [LinearMap.baseChange_comp] at ht
    exact LinearMap.congr_fun ht t
  have hHecke (t : Λ ⊗[Λ] H.V) :
      e (T.baseChange Λ t) = (doubleCoset J x : LevelHeckeAlgebra Λ J.subgroup) • e t := by
    rw [he, he, hLegBase, doubleCoset_smul]
    exact fixedVectorsBaseChangeEquiv_heckeOperator Λ baseTower.V.representation
      baseTower.V.isSmooth J J x _
  let Γ := (fixedVectorsHeckeMap J.subgroup (((extendedTower i).ρ γ).asHom)).restrictScalars Λ
  have hGal (t : Λ ⊗[Λ] H.V) : e (gal.baseChange Λ t) = Γ (e t) :=
    congrArg (fun f => f.hom t) (eGal.hom.comm γ)
  have hConj : e.conj ((T.comp gal).baseChange Λ) =
      (DistribSMul.toLinearMap Λ _ (doubleCoset J x : LevelHeckeAlgebra Λ J.subgroup)).comp Γ := by
    apply LinearMap.ext
    intro t
    obtain ⟨u, rfl⟩ := e.surjective t
    change e (((T.comp gal).baseChange Λ) (e.symm (e u))) =
      (doubleCoset J x : LevelHeckeAlgebra Λ J.subgroup) • Γ (e u)
    rw [e.symm_apply_apply, LinearMap.baseChange_comp, LinearMap.comp_apply, hHecke, hGal]
  unfold cmHarrisTowerFixedHeckeGaloisTrace
  simp only [levelHeckeCombination, Finset.sum_singleton, map_one, one_smul]
  rw [← hConj, LinearMap.trace_conj', trace_baseChange_of_field, Algebra.algebraMap_self_apply]

variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p) (g : TameGroup D p)

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "V" => cmSmallTameHeckeRefinement U g
local notation "Z" => cmSmallTameHeckeLevel U g
local notation "hVU" => smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le_base U g)
local notation "inclusion" => smallCMInclusion D hVU
local notation "b" => Kp.smallProductLevelFunctor.map
  (cmSmallTameInclusion (cmSmallTameHeckeRefinement_le U g) ≫ cmSmallTameHeckeRight U g)

/-- In the ordinary Hecke convention, the adelic representative of the tame transporter. -/
def cmHarrisTameHeckeAdelicElement : D.rationalInvolution.FiniteAdelicPoints :=
  smallCMArrowElement D b

local notation "a" => cmHarrisTameHeckeAdelicElement Kp U g
local notation "d" => (inverseOpposite (wide V).obj).subgroup.relIndex
  (heckeLevel (inverseOpposite (wide U).obj) (inverseOpposite (wide U).obj) a).subgroup

variable (v : FinitePlacesAbove F (rationalPrimePlace p))

local notation "w" => (placeConj (E := E) (rationalPrimePlace p) v).1
local notation "γ" => localRestriction w
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) w)) (geometricFrobeniusLift w)

private local instance : ((wide V).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

private local instance : Fintype (SmallCMResidualGroup D (wide U) (wide V)) :=
  letI := smallCMResidualGroup_finite D (wide U) (wide V)
  Fintype.ofFinite _

local notation "e" => cmHarrisLatticeExponent D ρ ℓ inclusion
local notation "he" => cmHarrisLatticeScaled_exponent D ρ ℓ inclusion
local notation "scaledRight" => cmScaledLevelLeast D ρ ℓ b
local notation "normalTrace(" i ", " j ")" => cmHarrisNormalLefschetzGenericTrace D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
  q w ρ ℓ existence geometry hRigid (wide U) (wide V) hVU e he scaledRight lam i j

private theorem normalizedNormalTrace_eq_heckeGaloisTrace (i j : ℕ) :
    (d : Λ)⁻¹ * normalTrace(i, j) = towerTrace(wide U, i, {a}, (fun _ => 1), γ ^ j) := by
  have hVZ : (inverseOpposite (wide V).obj).subgroup ≤
      (heckeLevel (inverseOpposite (wide U).obj) (inverseOpposite (wide U).obj) a).subgroup := by
    rw [cmHarrisTameHeckeAdelicElement, ← cmSmallTameHeckeLevel_product_ordinary U g Kp]
    exact Subgroup.comap_mono (smallProductLevel_le Kp (cmSmallTameHeckeRefinement_le U g))
  have hfix := fixedVectorComparison (P := P) dualityNaturality existence geometry q hRigid ρ ℓ lam i
  have hOp := cmHarrisLambdaNormalTrace_comp_transporter D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
    q ℓ ρ existence geometry hRigid lam i (wide U) (wide V) hVU e he b hfix hVZ
  unfold cmHarrisNormalLefschetzGenericTrace
  change (d : Λ)⁻¹ • LinearMap.trace Λ _ _ = _
  rw [← map_smul, ← LinearMap.comp_assoc, ← LinearMap.smul_comp]
  exact (congrArg (fun T => LinearMap.trace Λ _
      (T.comp (((Hlev i).obj (op (wide U))).ρ (γ ^ j)).asHom.hom)) hOp).trans
    (trace_levelHecke_eq_singleton (P := P) dualityNaturality existence geometry q hRigid ρ ℓ lam
      i (wide U) hfix a (γ ^ j))

/-- The index-normalized normal-refinement Lefschetz number is the alternating
trace of the ordinary double coset and conjugate-place Frobenius on the tower. -/
theorem cmHarrisTameHeckeLefschetzNumber_eq_heckeGaloisTrace
    (ℓ' : PrimeToFinitePlace p) (lam' : FinitePlacesAbove K ℓ'.1)
    [∀ B : SmallCMLevel D, HasDerivedCategory.{wS}
      (ModuleSheaf (Xbar B) (HarrisCoefficientIntegers K ℓ'.1))]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ'.1))]
    (j : ℕ) :
    cmHarrisTameHeckeLefschetzNumber (P := P) Kp v dualityNaturality existence geometry q hRigid
        U ρ ℓ' lam' g j =
      ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam'.1) ^ i.val *
        cmHarrisTowerFixedHeckeGaloisTrace D C P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability P.square P.universality
          dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
          q ρ existence geometry hRigid (wide U) ℓ'.1 lam' i.val {a} (fun _ => 1) (γ ^ j) := by
  unfold cmHarrisTameHeckeLefschetzNumber
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  exact congrArg ((-1 : FiniteCompletion K lam'.1) ^ i.val * ·)
    (normalizedNormalTrace_eq_heckeGaloisTrace (P := P) dualityNaturality existence geometry
      q hRigid ρ ℓ'.1 lam' Kp U g v i.val j)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
