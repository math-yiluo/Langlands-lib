import Langlands.Shimura.PEL.HarrisKottwitzAwayLevelFieldFrame
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTuplePoint
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualAway

/-! # Integral refinement points from a single away frame -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {U W V V' : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "c" => traitAwayPoint v
local notation "κ" => LocalResidueClosure v.1
local notation "S" => traitGeometricBase v
local notation "X₀" => t.representative.tuple
local notation "Frame" => (X₀).AwayFrame hAway compatibility c
local notation "Tuple" W:max =>
  WithAwayLevel (Dat := Dat) (P := P) (s := (S).obj.hom) hAway compatibility W

/-- Attach the orbit of the same away frame at the chosen tame level. -/
def traitFramedTuple (V : TameLevel D p) (η : Frame) : Tuple V := by
  letI : Algebra L K := j.toAlgebra
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  exact ⟨X₀, AwayLevel.ofFieldFrame (Ω := κ) (C := C) (X := X₀) V η⟩

@[simp]
theorem traitFramedTuple_orbit (V : TameLevel D p) (η : Frame) :
    (t.traitFramedTuple V η).level.orbit c = TameOrbit.mk V (fun x => η.1 x) := by
  let : Algebra L K := j.toAlgebra
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  exact AwayLevel.ofFieldFrame_orbit_identity (Ω := κ) (C := C) (X := X₀) (U := V) η

theorem traitFramedTuple_translate_one (η : Frame) (f : V ⟶ V') (hf : f.element = 1) :
    (t.traitFramedTuple V η).translate f = t.traitFramedTuple V' η := by
  apply congrArg (WithAwayLevel.mk (X₀))
  let : Algebra L K := j.toAlgebra
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  apply AwayLevel.ext_orbit_identity (Ω := κ) (C := C) (X := X₀)
  change TameOrbit.translate f ((t.traitFramedTuple V η).level.orbit c) =
    (t.traitFramedTuple V' η).level.orbit c
  rw [traitFramedTuple_orbit, TameOrbit.translate_mk, hf, traitFramedTuple_orbit]
  change TameOrbit.mk V' (fun x => η.1 (x * 1)) = _
  simp only [mul_one]

/-- A frame refining the representative's orbit lifts the original point through the level map. -/
theorem traitFramedTuple_point_over
    (RV : IntegralRepresentation Dat P hAway compatibility V) (η : Frame)
    (f : V ⟶ W) (hf : f.element = 1)
    (hη : t.representative.level.orbit c = TameOrbit.mk W (fun x => η.1 x)) :
    RV.tuplePoint (t.traitFramedTuple V η) ≫ RV.levelMap f RW = y := by
  rw [RV.tuplePoint_translate RW _ f, t.traitFramedTuple_translate_one η f hf]
  have he : t.traitFramedTuple W η = t.representative := by
    apply congrArg (WithAwayLevel.mk (X₀))
    let : Algebra L K := j.toAlgebra
    let := placeClosedResidueAlgebra v.1
    let := placeClosedResidue_isAlgClosure v.1
    let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
    apply AwayLevel.ext_orbit_identity (Ω := κ) (C := C) (X := X₀)
    change (t.traitFramedTuple W η).level.orbit c = t.representative.level.orbit c
    rw [t.traitFramedTuple_orbit, hη]
  rw [he]
  exact RW.tuplePoint_of_represents _ _ (funext t.represents)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
