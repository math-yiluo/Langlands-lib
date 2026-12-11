import Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusRefinement
import Langlands.Shimura.PEL.HarrisKottwitzTraitModelPoint
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointLattice
import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres

/-! # Same-frame lifts for the Harris fixed-point coefficient calculation -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private modelLevelMap from
  Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
open private exists_traitFrobenius_translate_frame from
  Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusRefinement
open private pointValue_injective from
  Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres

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
  (g : TameGroup D p)
  (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U g))
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L g RW)

local notation "W" => CompactOpenLevel.heckeLevel U U g
local notation "a₀" => CompactOpenLevel.heckeLeft U U g
local notation "b₀" => CompactOpenLevel.heckeRight U U g
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "levelMap" R:max f:max S:max =>
  modelLevelMap D (F₀ := F₀) (C := C) (Dat := Dat) v (P := P)
    (hAway := hAway) (compatibility := compatibility) R f S
local notation "T" r:max => (traitModel v (M.models r).scheme).left
local notation "refineMap" r:max => levelMap (M.models r) (CompactOpenLevel.inclusion (M.ref_le r)) RW
local notation "leftLift" r:max => levelMap (M.models r) (M.leftLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "rightLift" r:max => levelMap (M.models r) (M.rightLift r) (L.models r) ≫ (L.modelIso r).inv
local notation "c" => IntegralRepresentation.traitAwayPoint v
local notation "B" => PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)
local notation "frobenius" m:max => localResidueSpectrumMap v.1 (geometricFrobeniusLift v.1 ^ m)

local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)

variable {D v ρ ℓ lam RU L g RW}
variable {m : ℕ} {z : traitCorrespondenceFixedPoints v a b m}
  (t : IntegralRepresentation.FixedTuple RW (a₀) (b₀) (traitGeometricFrobenius v m)
    (traitFixedPointHomEquiv v (RW.levelMap (a₀) RU) (RW.levelMap (b₀) RU) m z).1)

local notation "Frame" => t.representative.tuple.AwayFrame hAway compatibility c

/-- The point on a represented coefficient refinement obtained using the
away frame of the original fixed tuple. -/
def PointCountHeckeCoefficients.fixedPointRefinementLift (η : Frame) (r : ℕᵒᵖ) : Z ⟶ T r :=
  traitModelPoint v ((M.models r).tuplePoint (t.traitFramedTuple (M.refinements r) η))

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
theorem PointCountHeckeCoefficients.fixedPointRefinementLift_over (η : Frame)
    (hη : t.representative.level.orbit c = TameOrbit.mk (W) (fun x => η.1 x)) (r : ℕᵒᵖ) :
    M.fixedPointRefinementLift t η r ≫ refineMap r = traitCorrespondencePoint v z.1 := by
  unfold PointCountHeckeCoefficients.fixedPointRefinementLift modelLevelMap
  rw [traitModelPoint_comp,
    t.traitFramedTuple_point_over (M.models r) η (CompactOpenLevel.inclusion (M.ref_le r)) rfl hη,
    traitModelPoint_fixedPointHomEquiv]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- The deck element is independent of the coefficient stage. It acts through
the stage quotient and satisfies the Frobenius equation on the two lifts. -/
theorem PointCountHeckeCoefficients.exists_fixedPointRefinementLift_deck (η : Frame)
    (hη : t.representative.level.orbit c = TameOrbit.mk (W) (fun x => η.1 x)) :
    ∃ u : U.subgroup,
      (∀ x : B, t.traitFrobeniusAwayMap (η.1 (x * (g.unop.val.1 : B))) =
        η.1 (x * ((u.1⁻¹).unop.val.1 : B))) ∧
      ∀ r : ℕᵒᵖ, let s := M.fixedPointRefinementLift t η r
        frobenius m ≫ (s ≫ leftLift r) ≫
          ((L.covers.action r).ρ (L.quotient r u)).asHom.left = s ≫ rightLift r := by
  obtain ⟨u, hu⟩ := exists_traitFrobenius_translate_frame t η hη rfl
  refine ⟨u, hu, fun r => ?_⟩
  let := L.ref_normal r
  obtain ⟨u', hu', he⟩ := t.traitRefinementDeckRelation (M.models r) (L.models r)
    (L.ref_le r) (M.leftLift r) (M.rightLift r) η hη rfl (M.left_element r) (M.right_element r)
  have huu : u' = u := by
    have hv := (hu' 1).symm.trans (hu 1)
    have hval : ((u'.1⁻¹).unop.val.1 : B) = ((u.1⁻¹).unop.val.1 : B) := by
      apply η.1.injective
      simpa only [one_mul] using hv
    exact Subtype.ext (inv_injective (pointValue_injective (D := D) (p := p) hval))
  subst u'
  let k := CompactOpenLevel.normalInverseArrow U (L.refinements.obj r) (L.ref_le r) u
  let x := (M.models r).tuplePoint (t.traitFramedTuple (M.refinements r) η)
  let a' := (M.models r).levelMap (M.leftLift r) (L.models r)
  let b' := (M.models r).levelMap (M.rightLift r) (L.models r)
  let d' := (L.models r).levelMap k (L.models r)
  have h := congrArg (traitModelPoint v) he
  change traitModelPoint v ((x ≫ a') ≫ d') =
    traitModelPoint v (traitGeometricFrobenius v m ≫ (x ≫ b')) at h
  rw [← traitModelPoint_frobenius, ← traitModelPoint_comp v (x ≫ a') d',
    ← traitModelPoint_comp v x a', ← traitModelPoint_comp v x b'] at h
  simp only [Category.assoc] at h
  have hdeck : ((L.covers.action r).ρ (L.quotient r u)).asHom.left ≫ (L.modelIso r).hom =
      (L.modelIso r).hom ≫ levelMap (L.models r) k (L.models r) :=
    L.model_deck r u
  apply (cancel_mono (L.modelIso r).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hdeck, Iso.inv_hom_id_assoc]
  change frobenius m ≫ (traitModelPoint v x ≫
      (traitLevelMap v a').left ≫ (traitLevelMap v d').left) =
    traitModelPoint v x ≫ (traitLevelMap v b').left
  rw [h, ← Category.assoc, traitGeometricFrobenius_residueSpectrum v, Category.id_comp]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- The first-leg cover lift is obtained by attaching the chosen frame to the
first-leg refinement level. -/
theorem PointCountHeckeCoefficients.fixedPointRefinementLift_left (η : Frame) (r : ℕᵒᵖ) :
    M.fixedPointRefinementLift t η r ≫ leftLift r =
      traitModelPoint v ((L.models r).tuplePoint (t.traitFramedTuple (L.refinements.obj r) η)) ≫
        (L.modelIso r).inv := by
  unfold PointCountHeckeCoefficients.fixedPointRefinementLift modelLevelMap
  rw [← Category.assoc, traitModelPoint_comp, (M.models r).tuplePoint_translate,
    t.traitFramedTuple_translate_one η (M.leftLift r) (M.left_element r)]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
theorem PointCountHeckeCoefficients.fixedPointRefinementLift_left_transition (η : Frame)
    {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (M.fixedPointRefinementLift t η i ≫ leftLift i) ≫ (L.covers.obj.map f).left =
      M.fixedPointRefinementLift t η j ≫ leftLift j := by
  rw [M.fixedPointRefinementLift_left t η i, M.fixedPointRefinementLift_left t η j]
  apply (cancel_mono (L.modelIso j).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [L.model_transition f, Iso.inv_hom_id_assoc]
  unfold modelLevelMap
  rw [traitModelPoint_comp, (L.models i).tuplePoint_translate,
    t.traitFramedTuple_translate_one η (L.refinements.map f) (L.ref_transition f)]

end Langlands.Shimura.PEL.KottwitzPointCount
