import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualAway
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction
import Mathlib.GroupTheory.DoubleCoset

/-! # The away Hecke double coset of virtual Frobenius -/

open CategoryTheory NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}

local notation "V" => PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "a" => CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹)
local notation "b" => CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)
local notation "c" => traitAwayPoint v
local notation "H" => (CompactOpenLevel.inverseOpposite U).subgroup

variable {RW : IntegralRepresentation Dat P hAway compatibility
    (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

/-- In the given away frame, virtual Frobenius is right multiplication
by a point of the ordinary Hecke double coset. -/
abbrev TraitFrobeniusAwayHeckeStatement
    (η : t.representative.tuple.AwayFrame hAway compatibility c) : Prop :=
    ∃ δ ∈ DoubleCoset.doubleCoset g H H,
      ∀ x : V, t.traitFrobeniusAwayMap (η.1 x) = η.1 (x * (δ.val.1 : V))

/-- Every frame representing the fixed tuple's source level at the residue point
satisfies the away Hecke condition. -/
theorem exists_traitFrobeniusAway_mem_doubleCoset
    (η : t.representative.tuple.AwayFrame hAway compatibility c)
    (hη : t.representative.level.orbit c = TameOrbit.mk _ (fun x => η.1 x)) :
    t.TraitFrobeniusAwayHeckeStatement η := by
  have ho := t.traitFrobenius_translatedOrbit
  change TameOrbit.postcomp t.traitFrobeniusAwayMap
      (TameOrbit.translate b (t.representative.level.orbit c)) =
    TameOrbit.translate a (t.representative.level.orbit c) at ho
  rw [hη, TameOrbit.translate_mk, TameOrbit.translate_mk, TameOrbit.postcomp_mk] at ho
  let := precomposition (D := D) (p := p) (t.representative.tuple.AwayTate c)
  change RightOrbit.mk U.subgroup
      ((t.traitFrobeniusAwayMap : _ → _) ∘ fun x : V => η.1 (x * ((g⁻¹).val.1 : V))) =
    RightOrbit.mk U.subgroup (fun x : V => η.1 (x * 1)) at ho
  simp only [mul_one] at ho
  obtain ⟨u, hu, he⟩ := (RightOrbit.mk_eq_mk U.subgroup _ _).mp ho.symm
  refine ⟨g * u.unop, DoubleCoset.mem_doubleCoset.mpr ?_, ?_⟩
  · refine ⟨1, (H).one_mem, u.unop, ?_, by rw [one_mul]⟩
    exact (CompactOpenLevel.mem_inverseOpposite U u.unop).mpr (U.subgroup.inv_mem hu)
  · intro x
    have hx := congrFun he (x * (g.val.1 : V))
    change t.traitFrobeniusAwayMap (η.1 ((x * (g.val.1 : V)) * ((g⁻¹).val.1 : V))) =
      η.1 ((x * (g.val.1 : V)) * (u.unop.val.1 : V)) at hx
    change t.traitFrobeniusAwayMap (η.1 x) =
      η.1 (x * ((g.val.1 : V) * (u.unop.val.1 : V)))
    have hg : (g.val.1 : V) * ((g⁻¹).val.1 : V) = 1 := (g.val.1).mul_inv
    simpa only [mul_assoc, hg, mul_one] using hx

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
