import Langlands.Shimura.PEL.HarrisKottwitzTraitFrameRefinement
import Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusLevel
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions

/-! # The refined Frobenius relation on integral tuple points -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000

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
    {U W V Z : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "c" => traitAwayPoint v
local notation "B" => PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "X₀" => t.representative.tuple
local notation "Frame" => (X₀).AwayFrame hAway compatibility c
local notation "φ" => traitGeometricFrobenius v m

private theorem exists_traitFrobenius_translate_frame (η : Frame)
    (hη : t.representative.level.orbit c = TameOrbit.mk W (fun x => η.1 x))
    (ha : a.element = 1) :
    ∃ u : U.subgroup, ∀ x : B,
      t.traitFrobeniusAwayMap (η.1 (x * (b.element.unop.val.1 : B))) =
        η.1 (x * ((u.1⁻¹).unop.val.1 : B)) := by
  have ho := t.traitFrobenius_translatedOrbit
  change TameOrbit.postcomp t.traitFrobeniusAwayMap
      (TameOrbit.translate b (t.representative.level.orbit c)) =
    TameOrbit.translate a (t.representative.level.orbit c) at ho
  rw [hη, TameOrbit.translate_mk, TameOrbit.translate_mk, TameOrbit.postcomp_mk, ha] at ho
  let := precomposition (D := D) (p := p) ((X₀).AwayTate c)
  change RightOrbit.mk U.subgroup
      ((t.traitFrobeniusAwayMap : _ → _) ∘ fun x : B => η.1 (x * (b.element.unop.val.1 : B))) =
    RightOrbit.mk U.subgroup (fun x : B => η.1 (x * 1)) at ho
  simp only [mul_one] at ho
  obtain ⟨u, hu, he⟩ := (RightOrbit.mk_eq_mk U.subgroup _ _).mp ho.symm
  refine ⟨⟨u⁻¹, U.subgroup.inv_mem hu⟩, fun x => ?_⟩
  have hx := congrFun he x
  change t.traitFrobeniusAwayMap (η.1 (x * (b.element.unop.val.1 : B))) =
    η.1 (x * (u.unop.val.1 : B)) at hx
  change t.traitFrobeniusAwayMap (η.1 (x * (b.element.unop.val.1 : B))) =
    η.1 (x * (((u⁻¹)⁻¹).unop.val.1 : B))
  rw [inv_inv]
  exact hx

/-- In the same frame at the refined level, the element giving virtual Frobenius
also gives the deck transformation between the two represented lifts. -/
abbrev TraitRefinementDeckRelationStatement
    (RV : IntegralRepresentation Dat P hAway compatibility V)
    (RZ : IntegralRepresentation Dat P hAway compatibility Z)
    (hZU : Z.subgroup ≤ U.subgroup) [(Z.subgroup.subgroupOf U.subgroup).Normal]
    (a' b' : V ⟶ Z) (η : Frame) : Prop :=
  ∃ u : U.subgroup,
    (∀ x : B, t.traitFrobeniusAwayMap (η.1 (x * (b.element.unop.val.1 : B))) =
      η.1 (x * ((u.1⁻¹).unop.val.1 : B))) ∧
    (RV.tuplePoint (t.traitFramedTuple V η) ≫ RV.levelMap a' RZ) ≫
        RZ.levelMap (CompactOpenLevel.normalInverseArrow U Z hZU u) RZ =
      φ ≫ (RV.tuplePoint (t.traitFramedTuple V η) ≫ RV.levelMap b' RZ)

theorem traitRefinementDeckRelation
    (RV : IntegralRepresentation Dat P hAway compatibility V)
    (RZ : IntegralRepresentation Dat P hAway compatibility Z)
    (hZU : Z.subgroup ≤ U.subgroup) [(Z.subgroup.subgroupOf U.subgroup).Normal]
    (a' b' : V ⟶ Z) (η : Frame)
    (hη : t.representative.level.orbit c = TameOrbit.mk W (fun x => η.1 x))
    (ha : a.element = 1) (ha' : a'.element = 1) (hb' : b'.element = b.element) :
    t.TraitRefinementDeckRelationStatement RV RZ hZU a' b' η := by
  obtain ⟨u, hu⟩ := t.exists_traitFrobenius_translate_frame η hη ha
  let k := CompactOpenLevel.normalInverseArrow U Z hZU u
  let x := t.traitFramedTuple V η
  refine ⟨u, hu, ?_⟩
  change (RV.tuplePoint x ≫ RV.levelMap a' RZ) ≫ RZ.levelMap k RZ =
    φ ≫ (RV.tuplePoint x ≫ RV.levelMap b' RZ)
  rw [RV.tuplePoint_translate RZ x a', RV.tuplePoint_translate RZ x b',
    RZ.tuplePoint_translate RZ _ k, RZ.tuplePoint_precomp]
  symm
  apply RZ.tuplePoint_congr
  have he : TameOrbit.postcomp t.traitFrobeniusAwayMap ((x.translate b').level.orbit c) =
      (((x.translate a').translate k).level.orbit c) := by
    change TameOrbit.postcomp t.traitFrobeniusAwayMap
      (TameOrbit.translate b' (x.level.orbit c)) =
        TameOrbit.translate k (TameOrbit.translate a' (x.level.orbit c))
    rw [t.traitFramedTuple_orbit, TameOrbit.translate_mk, TameOrbit.translate_mk,
      TameOrbit.translate_mk, TameOrbit.postcomp_mk, ha', hb']
    change TameOrbit.mk Z (fun z : B => t.traitFrobeniusAwayMap
      (η.1 (z * (b.element.unop.val.1 : B)))) =
        TameOrbit.mk Z (fun z : B => η.1 (z * ((u.1⁻¹).unop.val.1 : B) * 1))
    simp only [mul_one]
    exact congrArg (TameOrbit.mk Z) (funext hu)
  dsimp only [WithAwayLevel.pullbackOver, WithAwayLevel.translate]
  exact t.traitFrobeniusLevelIso (x.translate b').level ((x.translate a').translate k).level he

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
