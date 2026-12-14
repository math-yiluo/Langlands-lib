import Langlands.Representation.RealReductive.LimitCayleyWall
import Langlands.Representation.RealReductive.CompactCartanSliceChamber

/-! # Compact Weyl actions in the split parameter space -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

private theorem linear_eq_of_regular_value {E V J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] [Finite J] (f : J → E →ₗ[ℝ] V) (g : E →ₗ[ℝ] V)
    (hfg : ∀ a, ∃ i, f i a = g a) (a : E) (ha : Function.Injective fun i => f i a)
    (i : J) (hi : f i a = g a) : ∀ b, f i b = g b := by
  intro b
  choose p hp using fun t : ℝ => hfg (a + t • b)
  obtain ⟨s,t,hst,he⟩ := Finite.exists_ne_map_eq_of_infinite p
  have hs := hp s
  rw [he] at hs
  have hb : f (p t) b = g b := by
    apply smul_right_injective V (sub_ne_zero.mpr hst)
    change (s - t) • f (p t) b = (s - t) • g b
    rw [sub_smul, sub_smul]
    have hd := congrArg₂ (· - ·) hs (hp t)
    simpa only [map_add, map_smul, add_sub_add_left_eq_sub] using hd
  have hx := hp t
  rw [map_add, map_add, map_smul, map_smul, hb] at hx
  have hi' : i = p t := ha (hi.trans (add_right_cancel hx).symm)
  rw [hi', hb]

namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)
local notation "J" => R.compactWeylGroup k
variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) Δ)
  (hI : R.IsInnerType)

/-- The compact Weyl action on all parameters agrees with the inverse split index. -/
def IsWallWeylAction (j : J) (w : W) : Prop :=
  ∀ a : k →ₗ[ℝ] ℂ, w.val.symm ν(a) = ν(discreteSeriesWeylRate ht a j)

include hΔ hI in
set_option maxHeartbeats 1600000 in
private theorem exists_wall_weyl_value (a : k →ₗ[ℝ] ℂ) (j : J) :
    ∃ w : W, w.val ν(a) = ν(discreteSeriesWeylRate ht a j) := by
  apply (R.cartanSliceParameterCharacter_eq_iff hh.1 _ _).mp
  rw [P.splitWallParameter_character hh ht a hΔ,
    P.splitWallParameter_character hh ht (discreteSeriesWeylRate ht a j) hΔ]
  exact (R.compactCartanCentralCharacter_cartanConjForms hI ht hΔ
    (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht j.out) a).symm

include hΔ hI in
set_option maxHeartbeats 1900000 in
theorem isWallWeylAction_of_regular {a : k →ₗ[ℝ] ℂ} (ha : IsRealCorootRegular ν(a))
    (j : J) (w : W) (he : w.val.symm ν(a) = ν(discreteSeriesWeylRate ht a j)) :
    P.IsWallWeylAction hh ht j w := by
  let ht' := R.isSplitCartan_cartanSliceSubalgebra h hh.1
  let : Finite W := ht'.finite_rootReflectionGroup
  let L : (k →ₗ[ℝ] ℂ) →ₗ[ℝ] (H →ₗ[ℂ] ℂ) :=
    (R.cartanSliceFormLinear.comp (P.splitWallParameter hh)).restrictScalars ℝ
  let f (s : W) := (s.val.toLinearMap.restrictScalars ℝ).comp L
  let g := L.comp (R.cartanConjForms
    (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht j.out)).toLinearMap
  exact linear_eq_of_regular_value f g (fun b => P.exists_wall_weyl_value hh ht hΔ hI b j)
    a (ha.injective ht') w⁻¹ he

open scoped TensorProduct in
set_option maxHeartbeats 1300000 in
theorem IsWallWeylAction.rate {j : J} {w : W} (hw : P.IsWallWeylAction hh ht j w)
    (a : k →ₗ[ℝ] ℂ) : P.wallCayleyRate hh ν(a) w = discreteSeriesWeylRate ht a j := by
  unfold wallCayleyRate
  rw [hw a]
  have he (η : h →ₗ[ℝ] ℂ) : R.cartanSliceRestrictForm h (R.cartanSliceForm h η) = η := by
    ext1 x
    change R.cartanSliceForm h η (R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] x)) = _
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
  rw [he, P.inverseCayleyForm_splitWallParameter]

include hΔ hI in
set_option maxHeartbeats 1500000 in
theorem existsUnique_wallWeylAction {a : k →ₗ[ℝ] ℂ} (ha : IsRealCorootRegular ν(a)) (j : J) :
    ∃! w : W, P.IsWallWeylAction hh ht j w := by
  obtain ⟨s,hs⟩ := P.exists_wall_weyl_value hh ht hΔ hI a j
  refine ⟨s⁻¹, P.isWallWeylAction_of_regular hh ht hΔ hI ha j s⁻¹ hs, ?_⟩
  intro w hw
  have he : w⁻¹ = s := ha.injective (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
    ((hw a).trans hs.symm)
  exact inv_eq_iff_eq_inv.mp he

include hΔ hI in
set_option maxHeartbeats 1800000 in
theorem wallWeylFiber_iff {a : k →ₗ[ℝ] ℂ} (ha : IsRealCorootRegular ν(a)) (j : J) (w : W) :
    (discreteSeriesWeylRate ht a j).comp (P.compactWallChart hh).toLinearMap =
      P.compactWallWeight hh (P.splitWallParameter hh a) w ↔ P.IsWallWeylAction hh ht j w := by
  have hr (s : W) (hs : P.IsWallWeylAction hh ht j s) :
      (discreteSeriesWeylRate ht a j).comp (P.compactWallChart hh).toLinearMap =
        P.compactWallWeight hh (P.splitWallParameter hh a) s := by
    rw [← P.wallCayleyRate_chart, IsWallWeylAction.rate P hh ht hs a]
  refine ⟨fun he => ?_, hr w⟩
  obtain ⟨s, hs, _⟩ := P.existsUnique_wallWeylAction hh ht hΔ hI ha j
  have he' := P.compactWallWeight_injective hh (P.splitWallParameter hh a) ha
    ((hr s hs).symm.trans he)
  exact he' ▸ hs

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

/-- Sum of determinants for the compact Weyl elements with this action on
the whole parameter space. -/
def wallActionSign (w : W) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : J => P.IsWallWeylAction hh ht j w), discreteSeriesWeylDet ht j

include hΔ hI in
theorem wallWeylSign_eq {a : k →ₗ[ℝ] ℂ} (ha : IsRealCorootRegular ν(a)) (w : W) :
    P.wallWeylSign hh ht a w = P.wallActionSign hh ht w := by
  unfold wallWeylSign wallActionSign
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) (fun _ _ => rfl)
  exact P.wallWeylFiber_iff hh ht hΔ hI ha j w

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
