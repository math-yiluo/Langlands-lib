import Langlands.Shimura.Coefficients.EtaleVaryingPointTransport
import Langlands.Shimura.PEL.HarrisKottwitzTraitHeckePointCoefficients

/-! # Pullback between Harris coefficient point frames -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Geometry Langlands.Geometry.EtaleDerivedGlobalPullback
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private constantTerminalSectionsPullback_id from
  Langlands.Shimura.Coefficients.EtaleVaryingPointAction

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
  (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)
  {Ω : Type} [CommRing Ω] [IsStrictlyHenselianLocalRing Ω]

local notation "Oλ" => lam.1.adicCompletionIntegers Kcoeff
local notation "Base" => (traitModel v RU.scheme).left
local notation "Mod" => ModuleCat.{0} Oλ
local notation "Z" => Spec (CommRingCat.of Ω)
local notation "Top" => (⊤_ Scheme.Etale Z)
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology Z) Mod
local notation "diagram" =>
  PointCountLevelCoefficients.coefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L
local notation "evaluate" => PointCountLevelCoefficients.pointLiftEvaluation D v ρ ℓ lam RU L

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- A deck relation between scheme lifts determines pullback on the two
Harris coefficient point frames at that stage. -/
def PointCountLevelCoefficients.PointLiftEvaluationPullbackStatement
    (q₁ q₂ : Z ⟶ Base) (f : Z ⟶ Z) [Etale f] (hf : f ≫ q₁ = q₂)
    (r : ℕᵒᵖ) (l₁ l₂ : Z ⟶ (L.covers.action r).V.left)
    (h₁ : l₁ ≫ (L.covers.action r).V.hom = q₁)
    (h₂ : l₂ ≫ (L.covers.action r).V.hom = q₂)
    (u : L.groups.obj r) : Prop :=
  f ≫ l₁ ≫ ((L.covers.action r).ρ u).asHom.left = l₂ →
    (pointSectionsPullbackAlong (diagram) q₁ q₂ f hf).app r ≫ evaluate q₂ r l₂ h₂ =
      evaluate q₁ r l₁ h₁ ≫ ((L.modules.action r).ρ u).asHom

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
theorem PointCountLevelCoefficients.pointLiftEvaluation_pullback
    (q₁ q₂ : Z ⟶ Base) (f : Z ⟶ Z) [Etale f] (hf : f ≫ q₁ = q₂)
    (r : ℕᵒᵖ) (l₁ l₂ : Z ⟶ (L.covers.action r).V.left)
    (h₁ : l₁ ≫ (L.covers.action r).V.hom = q₁)
    (h₂ : l₂ ≫ (L.covers.action r).V.hom = q₂)
    (u : L.groups.obj r) :
    PointCountLevelCoefficients.PointLiftEvaluationPullbackStatement D v ρ ℓ lam RU L
      q₁ q₂ f hf r l₁ l₂ h₁ h₂ u := by
  intro hu
  let Y := L.covers.action r
  let M := L.modules.action r
  let B := (etaleTorsorPullbackFunctor q₁ (L.groups.obj r)).obj Y
  let B₂ := (etaleTorsorPullbackFunctor q₂ (L.groups.obj r)).obj Y
  let b : Top ⟶ B.V := etalePointFrameOfLift q₁ Y.V l₁ h₁
  let b' := b ≫ (B.ρ u).asHom
  let c : Top ⟶ B₂.V := etalePointFrameOfLift q₂ Y.V l₂ h₂
  let δ := terminal.from ((EtalePullback.siteMap f).obj Top)
  have hδ : δ.left ≫ (Top).hom = (Top).hom ≫ f := δ.w
  have hb : b.left ≫ pullback.fst Y.V.hom q₁ = (Top).hom ≫ l₁ :=
    etalePointFrameOfLift_fst q₁ Y.V l₁ h₁
  have hc : c.left ≫ pullback.fst Y.V.hom q₂ = δ.left ≫ b'.left ≫ pullback.fst Y.V.hom q₁ := by
    change (etalePointFrameOfLift q₂ Y.V l₂ h₂).left ≫ pullback.fst Y.V.hom q₂ =
      δ.left ≫ (b.left ≫ (B.ρ u).asHom.left) ≫ pullback.fst Y.V.hom q₁
    rw [etalePointFrameOfLift_fst, Category.assoc, etaleTorsorPullbackFunctor_ρ_fst,
      reassoc_of% hb, ← Category.assoc δ.left (Top).hom, hδ, Category.assoc, hu]
  let ε := inverseImageAssociatedGlobalEvaluation Y M q₁ b
  let ε' := inverseImageAssociatedGlobalEvaluation Y M q₁ b'
  let t := strictLocalConstantTerminalSectionsIso (A := Ω) (R := Oλ)
  let m := (M.ρ u).asHom
  have he := inverseImageAssociatedGlobalEvaluation_pullback Y M q₁ f hf b' c hc
  rw [constantTerminalSectionsPullback_id] at he
  have htranslate : ε' = ε ≫ ((Const).map m).hom.app (op Top) := by
    simp only [ε', ε, inverseImageAssociatedGlobalEvaluation,
      inverseImageAssociatedSectionEvaluation, Category.assoc]
    exact congrArg (fun z => _ ≫ _ ≫ z) (etaleAssociatedSectionEvaluation_translate B M b u)
  rw [pointSectionsPullbackAlong_app]
  change sectionsPullbackWithCoefficients f Oλ
      ((projectionInverseImageIso Oλ q₁ q₂ f hf).hom.app ((etaleAssociatedFunctor Base Y).obj M)) ≫
        (inverseImageAssociatedGlobalEvaluation Y M q₂ c ≫ t.inv.app M.V) =
      (ε ≫ t.inv.app M.V) ≫ m
  rw [← Category.assoc, he.trans (Category.comp_id ε'), htranslate, Category.assoc, Category.assoc]
  exact congrArg (ε ≫ ·) (t.inv.naturality m)

end Langlands.Shimura.PEL.KottwitzPointCount
