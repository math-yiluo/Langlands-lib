import Langlands.Endoscopy.Weighted.HullVolumes
import Langlands.Endoscopy.Weighted.WeightedCount
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-! # Uniform integral spans for weights of local Levi families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open StableOrbit LocalDuality Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u u' v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

namespace LeviHeight

variable {X W : Type*} [AddCommGroup X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (p : (X →+ ℝ) →ₗ[ℝ] W)

/-- Projected real heights taking integral values on all characters before projection. -/
def integralImage : Submodule ℤ W :=
  LinearMap.range (p.toAddMonoidHom.comp
    (AddMonoidHom.compHom (M := X) (Int.castAddHom ℝ))).toIntLinearMap

theorem integralImage_fg [Module.Finite ℤ (X →+ ℤ)] : (integralImage p).FG :=
  Submodule.fg_range _

theorem mem_integralImage (t : X →+ ℝ) (ht : ∀ χ, ∃ a : ℤ, (a : ℝ) = t χ) :
    p t ∈ integralImage p := by
  choose a ha using ht
  let z : X →+ ℤ :=
    { toFun := a
      map_zero' := by exact_mod_cast (ha 0).trans (map_zero t)
      map_add' := fun x y => by
        apply Int.cast_injective (α := ℝ)
        rw [Int.cast_add, ha, ha, ha, map_add] }
  have hz : (Int.castAddHom ℝ).comp z = t := AddMonoidHom.ext ha
  exact ⟨z, congrArg p hz⟩

end LeviHeight

/-- Multiplication by the unit indicator preserves any additive bound. -/
theorem LieSumData.weightedUnit_mem {F : Type*} [Field F] (A : LieSumData F)
    (c : A.C) (q : LeftQuotient (stabilizer A.G (A.point c))) {B : Submodule ℤ ℝ}
    (hq : arthurWeight A.μ (A.Y c q) ∈ B) : A.weightedUnit c q ∈ B := by
  induction q using Quotient.inductionOn with
  | h g =>
    change arthurWeight A.μ (A.Y c (Quotient.mk _ g)) *
      A.U.indicator (fun _ => (1 : ℝ)) (g⁻¹ • A.point c) ∈ B
    by_cases h : g⁻¹ • A.point c ∈ A.U
    · rwa [Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact B.zero_mem

namespace LocalLevi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)
  (h : Function.Bijective (LeviHeight.eval C.P C.L ρ e))

local instance relativeMeasurable : MeasurableSpace (relativeFlat e ρ S Set.univ) := borel _
local instance relativeBorel : BorelSpace (relativeFlat e ρ S Set.univ) := ⟨rfl⟩

theorem integralImage_fg :
    (LeviHeight.integralImage (LeviHeight.project C.P C.L ρ e h)).FG := by
  obtain ⟨_, _⟩ := rationalCharacterLattice F C.M C.redM
  have : Module.Finite ℤ (rationalCharacters C.M →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt ℤ).symm
  exact LeviHeight.integralImage_fg _

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {π' : UnramifiedQuotient F' Γ}
  (C' : LocalLevi π' ρ S) (h' : Function.Bijective (LeviHeight.eval C'.P C'.L ρ e))

/-- The original rational characters remain available in the new torus coordinates. -/
def CharactersPersist : Prop :=
  ∀ χ, ∃ χ', LeviHeight.restrict C.P C.L χ = LeviHeight.restrict C'.P C'.L χ'

theorem project_mem (hc : C.CharactersPersist C') (m : rationalPoints C'.M) :
    LeviHeight.project C'.P C'.L ρ e h' (-valuationHeight C'.M m) ∈
      LeviHeight.integralImage (LeviHeight.project C.P C.L ρ e h) := by
  let v := LeviHeight.lift C'.P C'.L ρ e h' (-valuationHeight C'.M m)
  let t := LeviHeight.eval C.P C.L ρ e v
  have ht : ∀ χ, ∃ a : ℤ, (a : ℝ) = t χ := by
    intro χ
    obtain ⟨χ', hχ⟩ := hc χ
    change ∃ a : ℤ, (a : ℝ) = e v.val (ratMap D.X (LeviHeight.restrict C.P C.L χ))
    rw [hχ, LeviHeight.lift_apply]
    refine ⟨(rationalCharacterValuation C'.M m).toAdd χ', ?_⟩
    rw [valuationHeight, neg_neg]
    rfl
  have he : LeviHeight.lift C.P C.L ρ e h t = v :=
    (LinearEquiv.ofBijective (LeviHeight.eval C.P C.L ρ e) h).symm_apply_apply _
  have hm := LeviHeight.mem_integralImage (LeviHeight.project C.P C.L ρ e h) t ht
  unfold LeviHeight.project at hm ⊢
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he] at hm ⊢
  exact hm

theorem CharactersPersist.refl : C.CharactersPersist C := fun χ => ⟨χ, rfl⟩

include h in
/-- One finitely generated subgroup works simultaneously for all local Levi data
sharing the frame, root action and Levi subset and retaining the base characters. -/
theorem exists_fg_weightedUnit :
    ∃ B : Submodule ℤ ℂ, B.FG ∧
      ∀ {E : Type u'} [Field E] [ValuativeRel E] [TopologicalSpace E]
        [IsNonarchimedeanLocalField E] {δ : UnramifiedQuotient E Γ}
        (A : LocalLevi δ ρ S) (hA : Function.Bijective (LeviHeight.eval A.P A.L ρ e)),
        C.CharactersPersist A → ∀ {y : RationalLie.Space A.M} (O : LocalOrbit A.i y)
        (c : (A.data e hA O).C) (q : LeftQuotient (stabilizer (A.data e hA O).G
          ((A.data e hA O).point c))), ((A.data e hA O).weightedUnit c q : ℂ) ∈ B := by
  obtain ⟨M, hM, hvol⟩ := exists_fg_hullVolumes volume _ (C.integralImage_fg e h)
  refine ⟨_, hM.map Complex.ofRealHom.toAddMonoidHom.toIntLinearMap, ?_⟩
  intro E _ _ _ _ δ A hA hc y O c q
  refine ⟨_, LieSumData.weightedUnit_mem _ _ _ ?_, rfl⟩
  induction q using Quotient.inductionOn with
  | h g =>
    change arthurWeight (O.data A.parabolics (LeviHeight.project A.P A.L ρ e hA) volume).μ
      ((O.data A.parabolics (LeviHeight.project A.P A.L ρ e hA) volume).Y c
        (Quotient.mk _ g)) ∈ M
    rw [O.weight]
    apply hvol _ (Set.finite_range _)
    rintro _ ⟨a, rfl⟩
    unfold LocalParabolics.vertex LocalParabolic.height
    exact C.project_mem e h A hA hc _

end LocalLevi
end Langlands.Endoscopy.Weighted
