import Langlands.Shimura.LevelHecke
import Langlands.Shimura.PEL.HarrisKottwitzIntegralNormalAction
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTuplePoint
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTuple

/-! # Changing representatives in a tame Hecke correspondence -/
open CategoryTheory AlgebraicGeometry Opposite NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section
open Langlands.Shimura Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Levels
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : CompactOpenLevel G} {g g' x : G}

private def relabelArrow (hx : x ∈ U.subgroup) (hy : g⁻¹ * x * g' ∈ U.subgroup) :
    heckeLevel U U g ⟶ heckeLevel U U g' where
  element := x
  respects k hk := by
    obtain ⟨hk₁, hk₂⟩ := LevelHecke.mem_heckeLevel.mp hk
    refine LevelHecke.mem_heckeLevel.mpr ⟨U.subgroup.mul_mem (U.subgroup.mul_mem
      (U.subgroup.inv_mem hx) hk₁) hx, ?_⟩
    rw [show g'⁻¹ * (x⁻¹ * k * x) * g' =
      (g⁻¹ * x * g')⁻¹ * (g⁻¹ * k * g) * (g⁻¹ * x * g') by group]
    exact U.subgroup.mul_mem (U.subgroup.mul_mem (U.subgroup.inv_mem hy) hk₂) hy

/-- Right translation by `x` identifies the two source levels. -/
def heckeRelabelIso (hx : x ∈ U.subgroup) (hy : g⁻¹ * x * g' ∈ U.subgroup) :
    heckeLevel U U g ≅ heckeLevel U U g' where
  hom := relabelArrow hx hy
  inv := relabelArrow (U.subgroup.inv_mem hx) (by
    rw [show g'⁻¹ * x⁻¹ * g = (g⁻¹ * x * g')⁻¹ by group]
    exact U.subgroup.inv_mem hy)
  hom_inv_id := by apply CompactOpenLevel.Arrow.ext; exact mul_inv_cancel x
  inv_hom_id := by apply CompactOpenLevel.Arrow.ext; exact inv_mul_cancel x
end Levels

open private TameOrbit.translate_eq_of_coset classTower_map_eq_of_coset
  IntegralRepresentation.levelMap_comp IntegralRepresentation.levelMap_id from
  Langlands.Shimura.PEL.HarrisKottwitzIntegralNormalAction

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
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : PrimeLocalBases K p} {U W : TameLevel D p}
    {W' : TameLevel D p}

namespace HeckeRelabel

variable (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RW' : IntegralRepresentation Dat P hAway compatibility W')
    {a b : W ⟶ U} {a' b' : W' ⟶ U} (e : W ≅ W')
    (ha : a.element⁻¹ * (e.hom ≫ a').element ∈ U.subgroup)
    (hb : b.element⁻¹ * (e.hom ≫ b').element ∈ U.subgroup)

include ha in
private theorem leg : RW.levelMap e.hom RW' ≫ RW'.levelMap a' RU = RW.levelMap a RU := by
  rw [← IntegralRepresentation.levelMap_comp]
  apply (uliftYoneda.{1} (C := PrimeLocalBases K p)).map_injective
  rw [RW.uliftYoneda_map_levelMap, RW.uliftYoneda_map_levelMap,
    classTower_map_eq_of_coset (Dat := Dat) (P := P) (hAway := hAway)
      (compatibility := compatibility) a (e.hom ≫ a') ha]

/-- The change of source on represented fixed morphisms. -/
def homEquiv (φ : S ⟶ S) :
    {y : S ⟶ RW.scheme // y ≫ RW.levelMap a RU = φ ≫ y ≫ RW.levelMap b RU} ≃
    {y : S ⟶ RW'.scheme // y ≫ RW'.levelMap a' RU = φ ≫ y ≫ RW'.levelMap b' RU} := by
  have hh : RW'.levelMap e.inv RW ≫ RW.levelMap e.hom RW' = 𝟙 _ := by
    rw [← IntegralRepresentation.levelMap_comp, e.inv_hom_id, IntegralRepresentation.levelMap_id]
  have hi : RW.levelMap e.hom RW' ≫ RW'.levelMap e.inv RW = 𝟙 _ := by
    rw [← IntegralRepresentation.levelMap_comp, e.hom_inv_id, IntegralRepresentation.levelMap_id]
  have hl := leg RU RW RW' e ha
  have hr := leg RU RW RW' e hb
  exact {
    toFun := fun y => ⟨y.val ≫ RW.levelMap e.hom RW', by
      rw [Category.assoc, Category.assoc, hl, hr, y.property]⟩
    invFun := fun y => ⟨y.val ≫ RW'.levelMap e.inv RW, by
      rw [← hl, ← hr, Category.assoc, Category.assoc, ← Category.assoc _ _ (RW'.levelMap a' RU),
        ← Category.assoc _ _ (RW'.levelMap b' RU), hh, Category.id_comp, Category.id_comp, y.property]⟩
    left_inv := fun y => Subtype.ext (by dsimp; rw [Category.assoc, hi, Category.comp_id])
    right_inv := fun y => Subtype.ext (by dsimp; rw [Category.assoc, hh, Category.comp_id]) }

variable {RW} {φ : S ⟶ S} {y : S ⟶ RW.scheme}
    (t : IntegralRepresentation.FixedTuple RW a b φ y)

/-- Translate the level of a representing tuple and keep the virtual isomorphism. -/
def tuple : IntegralRepresentation.FixedTuple RW' a' b' φ (y ≫ RW.levelMap e.hom RW') where
  representative := t.representative.translate e.hom
  represents c := by
    have hc : t.representative.componentClasses (S := S) =
        RW.represents.hom.app (op S) (ULift.up y) := funext t.represents
    rw [RW.class_comp_levelMap, ← hc, WithAwayLevel.componentClasses_translate]
    rfl
  virtualIso := {
    tupleIso := by
      have u := t.virtualIso.tupleIso
      dsimp only [WithAwayLevel.translate, WithAwayLevel.pullbackOver] at u ⊢
      exact u
    orbit_eq := fun q => by
      have h₁ : (t.representative.level.translate e.hom).translate a' =
          t.representative.level.translate a := by
        apply AwayLevel.ext_orbit
        intro z
        exact (TameOrbit.translate_comp e.hom a' (t.representative.level.orbit z)).trans
          (TameOrbit.translate_eq_of_coset a (e.hom ≫ a') ha _).symm
      have h₂ : (t.representative.level.translate e.hom).translate b' =
          t.representative.level.translate b := by
        apply AwayLevel.ext_orbit
        intro z
        exact (TameOrbit.translate_comp e.hom b' (t.representative.level.orbit z)).trans
          (TameOrbit.translate_eq_of_coset b (e.hom ≫ b') hb _).symm
      change TameOrbit.postcomp (t.virtualIso.tupleIso.awayMap q)
        ((((t.representative.level.translate e.hom).translate b').pullbackOver
          φ.hom.left (Over.w φ.hom)).orbit q) =
          ((t.representative.level.translate e.hom).translate a').orbit q
      rw [h₁, h₂]
      exact t.virtualIso.orbit_eq q }

end HeckeRelabel
end Langlands.Shimura.PEL.KottwitzPointCount
