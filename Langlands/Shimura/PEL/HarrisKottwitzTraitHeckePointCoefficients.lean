import Langlands.Shimura.Coefficients.EtaleRefinedPointFrameTransport
import Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients

/-! # The Harris Hecke coefficient map on point sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private modelLevelMap frameEvaluation reducedTransport from
  Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)
  (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove Kcoeff ℓ.1)
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)

local notation "Oλ" => lam.1.adicCompletionIntegers Kcoeff
local notation "I[" f "]" => inverseImage f Oλ
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} Oλ)
local notation "Base" => (traitModel v RU.scheme).left
local notation "levelMap" R:max f:max S:max =>
  modelLevelMap D (F₀ := F₀) (τ₀ := τ₀) (C := C) v (Dat := Dat) (P := P)
    (hAway := hAway) (compatibility := compatibility) R f S
local notation "ell" => CompletionPadic.residuePrime ℓ.1

variable (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)

local notation "diagram" =>
  PointCountLevelCoefficients.coefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L

section Evaluation

variable {Ω : Type} [CommRing Ω] [IsStrictlyHenselianLocalRing Ω]

local notation "Z" => Spec (CommRingCat.of Ω)

/-- Evaluate the coefficient sections at one stage in the point frame
defined by a scheme lift to the representing cover. -/
def PointCountLevelCoefficients.pointLiftEvaluation
    (q : Z ⟶ Base) (r : ℕᵒᵖ) (l : Z ⟶ (L.covers.action r).V.left)
    (hl : l ≫ (L.covers.action r).V.hom = q) :
    ((diagram ⋙ I[q]) ⋙ sections Z Oλ).obj r ⟶ L.modules.obj.obj r :=
  inverseImageAssociatedGlobalEvaluation (L.covers.action r) (L.modules.action r) q
      (etalePointFrameOfLift q (L.covers.action r).V l hl) ≫
    (strictLocalConstantTerminalSectionsIso (R := Oλ) (A := Ω)).inv.app (L.modules.obj.obj r)

end Evaluation

variable (g : TameGroup D p)
  (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U g))
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L g RW)

local notation "a" => levelMap RW (CompactOpenLevel.heckeLeft U U g) RU
local notation "b" => levelMap RW (CompactOpenLevel.heckeRight U U g) RU
local notation "T" r:max => (traitModel v (M.models r).scheme).left
local notation "refineMap" r:max => levelMap (M.models r) (CompactOpenLevel.inclusion (M.ref_le r)) RW
local notation "leftLift" r:max => levelMap (M.models r) (M.leftLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "rightLift" r:max => levelMap (M.models r) (M.rightLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "scaledTransport" r:max =>
  reducedTransport D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L g
    (ell ^ M.scaleExponent) M.preservesLattice r

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem PointCountHeckeCoefficients.transport_frameEvaluation (r : ℕᵒᵖ) :
    I[refineMap r].map (M.coefficientMap.app r) ≫
      (inverseImageComp Oλ a (refineMap r)).hom.app ((diagram).obj r) ≫
        inverseImageAssociatedLiftEvaluation (L.covers.action r) (L.modules.action r)
          (refineMap r ≫ a) (leftLift r) (M.left_over r) =
    (inverseImageComp Oλ b (refineMap r)).hom.app ((diagram).obj r) ≫
      inverseImageAssociatedLiftEvaluation (L.covers.action r) (L.modules.action r)
        (refineMap r ≫ b) (rightLift r) (M.right_over r) ≫
      (Const (T r)).map (scaledTransport r) := by
  have : Etale (refineMap r) := (M.refinementCover r).1
  have : Etale a := M.leftEtale
  have : Etale b := M.rightEtale
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨V⟩ := V
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [inverseImageAssociatedFrameEvaluation_ofLift_etale, inverseImageAssociatedFrameEvaluation_ofLift_etale]
  simpa only [frameEvaluation, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    PointCountLevelCoefficients.coefficients, etaleAssociatedVaryingSystem_obj] using
    M.transport_evaluation r V

variable {Ω : Type} [CommRing Ω] [IsStrictlyHenselianLocalRing Ω]

local notation "Z" => Spec (CommRingCat.of Ω)

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- In the point frames from a lift to the common Hecke refinement, the
correspondence coefficient at this stage is the scaled lattice transport. -/
theorem PointCountHeckeCoefficients.pointSections_transport
    (r : ℕᵒᵖ) (s : Z ⟶ T r) :
    (correspondencePointSectionsMap M.coefficientMap (s ≫ refineMap r)).app r ≫
        PointCountLevelCoefficients.pointLiftEvaluation D v ρ ℓ lam RU L
          ((s ≫ refineMap r) ≫ a) r (s ≫ leftLift r)
          (by
            change (s ≫ leftLift r) ≫ (L.covers.obj.obj r).hom = _
            rw [Category.assoc, M.left_over r, Category.assoc]) =
      PointCountLevelCoefficients.pointLiftEvaluation D v ρ ℓ lam RU L
          ((s ≫ refineMap r) ≫ b) r (s ≫ rightLift r)
          (by
            change (s ≫ rightLift r) ≫ (L.covers.obj.obj r).hom = _
            rw [Category.assoc, M.right_over r, Category.assoc]) ≫
        scaledTransport r := by
  have hv := PointCountHeckeCoefficients.transport_frameEvaluation D v ρ ℓ lam RU L g RW M r
  have hp := correspondencePointSectionsMap_refinedEvaluation_app (refineMap r)
    L.covers L.torsors L.modules s M.coefficientMap r (leftLift r) (rightLift r)
    (M.left_over r) (M.right_over r) (scaledTransport r) hv
  let e := strictLocalConstantTerminalSectionsIso (R := Oλ) (A := Ω)
  have hn := e.inv.naturality (scaledTransport r)
  change ((Const Z).map (scaledTransport r)).hom.app (op (⊤_ Scheme.Etale Z)) ≫
      e.inv.app (L.modules.obj.obj r) =
    e.inv.app (L.modules.obj.obj r) ≫ scaledTransport r at hn
  unfold PointCountLevelCoefficients.pointLiftEvaluation
  simp only [Category.assoc]
  rw [← Category.assoc, hp]
  simp only [Category.assoc]
  exact congrArg (fun f => _ ≫ f) hn

end Langlands.Shimura.PEL.KottwitzPointCount
