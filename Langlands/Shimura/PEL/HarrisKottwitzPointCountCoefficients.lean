import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleInverseImageRestriction
import Langlands.Global.CompletionPadic
import Langlands.Shimura.Coefficients.EtaleAssociatedTransportEvaluation
import Langlands.Shimura.Coefficients.Lattice
import Langlands.Shimura.Coefficients.VaryingCoverInverse
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall

/-! # Integral torsion coefficients at a Harris tame level -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Geometry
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
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Reductions

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- The `r`th coefficient stage reduces modulo the `(r+1)`st maximal-ideal power. -/
def successorReductionSystem (M : ModuleCat.{0} R) : ℕᵒᵖ ⥤ ModuleCat.{0} R where
  obj r := (powerReduction (IsLocalRing.maximalIdeal R) (r.unop + 1)).obj M
  map f := (transition (IsLocalRing.maximalIdeal R) (Nat.succ_le_succ (leOfHom f.unop))).app M
  map_id r := by
    change (transition _ (le_refl (r.unop + 1))).app M = _
    rw [transition_refl]
    rfl
  map_comp f g := by
    exact congrArg (fun t => t.app M)
      (transition_comp (IsLocalRing.maximalIdeal R)
        (Nat.succ_le_succ (leOfHom g.unop)) (Nat.succ_le_succ (leOfHom f.unop))).symm

end Reductions

section FrameEvaluation

variable {R : Type} [CommRing R] {X Y Z : Scheme.{0}} {G : Type} [Group G]

/-- Evaluate a pulled-back coefficient section in a frame on a common étale
refinement. The two comparisons identify the successive inverse images with
restriction to the composite chart. -/
private def frameEvaluation (f : Y ⟶ X) (d : Z ⟶ Y) [Etale (d ≫ f)]
    (cover : Action X.Etale G) (M : Action (ModuleCat.{0} R) G)
    (lift : Z ⟶ cover.V.left) (overBase : lift ≫ cover.V.hom = d ≫ f) (V : Z.Etale) :
    ((inverseImage f R ⋙ inverseImage d R).obj
      ((etaleAssociatedFunctor X cover).obj M)).obj.obj (op V) ⟶
      ((constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj M.V).obj.obj (op V) := by
  let F := (etaleAssociatedFunctor X cover).obj M
  let V' := (EtalePullback.siteMap (d ≫ f)).obj V
  let Vlift : V' ⟶ cover.V := MorphismProperty.Over.homMk (V.hom ≫ lift) (by
    change (V.hom ≫ lift) ≫ cover.V.hom = V.hom ≫ (d ≫ f)
    rw [Category.assoc, overBase])
  let e := (inverseImageComp R f d).app F ≪≫ (inverseImageIsoRestriction (d ≫ f) R).app F
  exact e.hom.hom.app (op V) ≫ etaleAssociatedSectionEvaluation cover M V' Vlift ≫
    ((EtalePullback.constantPullbackIso (d ≫ f) (ModuleCat.{0} R)).hom.app M.V).hom.app (op V)

end FrameEvaluation

section Level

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

local notation "Oλ" => lam.1.adicCompletionIntegers Kcoeff
local notation "Kλ" => FiniteCompletion Kcoeff lam.1
local notation "Vλ" => (Kλ ⊗[Kcoeff] Vcoeff)
local notation "σ" => D.rationalInvolution

/-- Evaluation at the coefficient prime in the ordinary inverse-opposite convention
for frame translations. -/
def tameLambdaAction : TameGroup D p →* (Vλ ≃ₗ[Kλ] Vλ) :=
  (ρ.actVia (FiniteExtension.completionMap ℓ.1 lam.1).toRatAlgHom).comp
    ((DefiniteForms.primeToLocalMap σ p ℓ).comp
      (CompactOpenLevel.inverseOppositeContinuousEquiv (G := (σ).PrimeToPoints p)).symm.toMonoidHom)

/-- Restrict a scalar multiple of a transporter to the coefficient lattice. -/
def latticeTransport (Λ : Submodule Oλ Vλ) (g : TameGroup D p) (m : ℕ)
    (hm : ∀ x : Λ, m • tameLambdaAction D ρ ℓ lam g x.1 ∈ Λ) : Λ →ₗ[Oλ] Λ :=
  (m • (tameLambdaAction D ρ ℓ lam g).toLinearMap.restrictScalars Oλ).restrict
    (fun x hx => hm ⟨x, hx⟩)

local notation "representation" V:max => IntegralRepresentation Dat P hAway compatibility V
private def modelLevelMap {U V : TameLevel D p}
    (RU : representation U) (f : U ⟶ V) (RV : representation V) :
    (traitModel v RU.scheme).left ⟶ (traitModel v RV.scheme).left :=
  (traitLevelMap v (RU.levelMap f RV)).left

variable {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)

local notation "Base" => (traitModel v RU.scheme).left
local notation "levelMap" R:max f:max S:max =>
  modelLevelMap D (F₀ := F₀) (τ₀ := τ₀) (C := C) v (Dat := Dat) (P := P)
    (hAway := hAway) (compatibility := compatibility) R f S
local notation "red" r:max =>
  powerReduction (IsLocalRing.maximalIdeal Oλ) (Opposite.unop r + 1)

/-- An integral λ-adic coefficient system obtained by finite étale descent from the
normal Tate-frame refinements of the given tame level. The quotient actions are
the reductions of the algebraic representation at the single place `lam`. -/
structure PointCountLevelCoefficients where
  lattice : Submodule Oλ Vλ
  isLattice : lattice.IsLattice Kλ
  stable : ∀ g : U.subgroup, ∀ x : lattice, tameLambdaAction D ρ ℓ lam g.1 x.1 ∈ lattice
  refinements : ℕᵒᵖ ⥤ TameLevel D p
  ref_le : ∀ r, (refinements.obj r).subgroup ≤ U.subgroup
  ref_normal : ∀ r, ((refinements.obj r).subgroup.subgroupOf U.subgroup).Normal
  ref_transition : ∀ {i j} (f : i ⟶ j), (refinements.map f).element = 1
  ref_kernel : ∀ r (g : U.subgroup), g.1 ∈ (refinements.obj r).subgroup ↔
    (red r).map (ModuleCat.ofHom (R := Oλ) (X := lattice) (Y := lattice)
      (latticeTransport D ρ ℓ lam lattice g.1 1 (fun x => by simpa using stable g x))) = 𝟙 _
  models : ∀ r, representation (refinements.obj r)
  groups : ℕᵒᵖ ⥤ GrpCat.{0}
  quotient : ∀ r, U.subgroup →* groups.obj r
  quotient_surjective : ∀ r, Function.Surjective (quotient r)
  quotient_kernel : ∀ r, (quotient r).ker = (refinements.obj r).subgroup.subgroupOf U.subgroup
  quotient_transition : ∀ {i j} (f : i ⟶ j) (g : U.subgroup),
    (groups.map f).hom (quotient i g) = quotient j g
  covers : EquivariantDiagram groups (Base).Etale
  torsors : ∀ r, IsFiniteGeometricTorsor Base (covers.action r)
  modelIso : ∀ r, (covers.obj.obj r).left ≅ (traitModel v (models r).scheme).left
  model_over : ∀ r, (modelIso r).hom ≫ levelMap (models r) (CompactOpenLevel.inclusion (ref_le r)) RU =
    (covers.obj.obj r).hom
  model_deck : ∀ r (g : U.subgroup),
    letI := ref_normal r
    (covers.ρ r (quotient r g)).asHom.left ≫ (modelIso r).hom =
      (modelIso r).hom ≫ levelMap (models r)
        (CompactOpenLevel.normalInverseArrow U (refinements.obj r) (ref_le r) g) (models r)
  model_transition : ∀ {i j} (f : i ⟶ j),
    (covers.obj.map f).left ≫ (modelIso j).hom =
      (modelIso i).hom ≫ levelMap (models i) (refinements.map f) (models j)
  modules : EquivariantDiagram groups (ModuleCat.{0} Oλ)
  reduction : modules.obj ≅ successorReductionSystem (ModuleCat.of Oλ lattice)
  reduction_action : ∀ r (g : U.subgroup),
    (modules.ρ r (quotient r g)).asHom ≫ reduction.hom.app r =
      reduction.hom.app r ≫ (red r).map
        (ModuleCat.ofHom (R := Oλ) (X := lattice) (Y := lattice)
          (latticeTransport D ρ ℓ lam lattice g.1 1 (fun x => by simpa using stable g x)))
  lisse : IsLisseReductionSystem
    (etaleAssociatedVaryingSystem Base covers torsors modules ⋙
      inverseImage (pullback.fst (traitModel v RU.scheme).hom (cmIntegralTraitClosedMap v.1)) Oλ)

/-- The coefficient diagram on the model, with the original descent transitions. -/
def PointCountLevelCoefficients.coefficients (L : PointCountLevelCoefficients D v ρ ℓ lam RU) :
    ℕᵒᵖ ⥤ ModuleSheaf Base Oλ :=
  etaleAssociatedVaryingSystem Base L.covers L.torsors L.modules

/-- The scaled lattice transport on the coefficient module of a descent cover. -/
private def reducedTransport (L : PointCountLevelCoefficients D v ρ ℓ lam RU)
    (g : TameGroup D p) (m : ℕ)
    (hm : ∀ x : L.lattice, m • tameLambdaAction D ρ ℓ lam g x.1 ∈ L.lattice) (r : ℕᵒᵖ) :
    L.modules.obj.obj r ⟶ L.modules.obj.obj r :=
  L.reduction.hom.app r ≫ (red r).map
    (ModuleCat.ofHom (R := Oλ) (X := L.lattice) (Y := L.lattice)
      (latticeTransport D ρ ℓ lam L.lattice g m hm)) ≫ L.reduction.inv.app r

variable (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)
  (g : TameGroup D p)
  (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U g))

local notation "W" => CompactOpenLevel.heckeLevel U U g
local notation "leftLeg" => levelMap RW (CompactOpenLevel.heckeLeft U U g) RU
local notation "rightLeg" => levelMap RW (CompactOpenLevel.heckeRight U U g) RU
local notation "diagram" =>
  PointCountLevelCoefficients.coefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L
local notation "ell" => CompletionPadic.residuePrime ℓ.1
local notation "refinementMap" S:max h:max => levelMap S (CompactOpenLevel.inclusion h) RW
local notation "frameLift" S:max a:max r:max =>
  levelMap S a ((L).models r) ≫ ((L).modelIso r).inv

/-- The integral coefficient map for a tame Hecke correspondence. On a
common represented refinement the two lifted Tate frames identify it with
the corresponding scalar multiple of the λ-adic lattice transport. -/
structure PointCountHeckeCoefficients where
  scaleExponent : ℕ
  preservesLattice : ∀ x : L.lattice,
    ell ^ scaleExponent • tameLambdaAction D ρ ℓ lam g x.1 ∈ L.lattice
  coefficientMap : diagram ⋙ inverseImage rightLeg Oλ ⟶ diagram ⋙ inverseImage leftLeg Oλ
  leftEtale : Etale leftLeg
  rightEtale : Etale rightLeg
  refinements : ℕᵒᵖ → TameLevel D p
  ref_le : ∀ r, (refinements r).subgroup ≤ (W).subgroup
  models : ∀ r, representation (refinements r)
  refinementCover : ∀ r,
    Etale (refinementMap (models r) (ref_le r)) ∧
      IsFinite (refinementMap (models r) (ref_le r)) ∧
      Surjective (refinementMap (models r) (ref_le r))
  leftLift : ∀ r, refinements r ⟶ L.refinements.obj r
  rightLift : ∀ r, refinements r ⟶ L.refinements.obj r
  left_element : ∀ r, (leftLift r).element = 1
  right_element : ∀ r, (rightLift r).element = g
  left_over : ∀ r, (frameLift (models r) (leftLift r) r) ≫ (L.covers.obj.obj r).hom =
    (refinementMap (models r) (ref_le r)) ≫ leftLeg
  right_over : ∀ r, (frameLift (models r) (rightLift r) r) ≫ (L.covers.obj.obj r).hom =
    (refinementMap (models r) (ref_le r)) ≫ rightLeg
  transport_evaluation : ∀ (r : ℕᵒᵖ) (V : (traitModel v (models r).scheme).left.Etale),
    let d := refinementMap (models r) (ref_le r)
    letI : Etale d := (refinementCover r).1
    letI := leftEtale
    letI := rightEtale
    let evaluateLeft := frameEvaluation leftLeg d (L.covers.action r) (L.modules.action r)
      (frameLift (models r) (leftLift r) r) (left_over r) V
    let evaluateRight := frameEvaluation rightLeg d (L.covers.action r) (L.modules.action r)
      (frameLift (models r) (rightLift r) r) (right_over r) V
    ((inverseImage d Oλ).map (coefficientMap.app r)).hom.app (op V) ≫ evaluateLeft =
      evaluateRight ≫ ((constantSheaf (traitModel v (models r).scheme).left.smallEtaleTopology
        (ModuleCat.{0} Oλ)).map
        (reducedTransport D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU L g
          (ell ^ scaleExponent) preservesLattice r)).hom.app (op V)

variable {D v ρ ℓ lam RU L g RW}

/-- The nonzero power of the coefficient prime inserted in the integral map. -/
def PointCountHeckeCoefficients.transportScalar
    (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L g RW) : Kλ :=
  (ell : Kλ) ^ M.scaleExponent

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
theorem PointCountHeckeCoefficients.transportScalar_ne_zero
    (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L g RW) :
    M.transportScalar ≠ 0 := by
  have : CharZero Kλ := Algebra.charZero_of_charZero Kcoeff Kλ
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (CompletionPadic.residuePrime_fact ℓ.1).1.ne_zero)

end Level

end Langlands.Shimura.PEL.KottwitzPointCount
