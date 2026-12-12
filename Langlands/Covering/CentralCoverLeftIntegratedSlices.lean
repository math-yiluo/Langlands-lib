import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Global.AdelicCompactEnvelopingIntegral
import Langlands.Topology.CompactBorelSection

/-! # Archimedean slices for compact integrals with a left variable -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Act" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "IG" => 𝓘(ℝ, smoothModel F d)

variable {Ω : Type w} [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

/-- A compact weighted integral of right translates admits a smooth slice at the
identity, killed there by each enveloping operator killing all the translated slices. -/
def CoverLeftIntegratedSliceStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  have _ := hπ
  have _ := ‹T2Space Ω›
  have _ := ‹CompactSpace Ω›
  have _ := ‹BorelSpace Ω›
  have _ := ‹IsFiniteMeasure ν›
  ∀ (a : C(Ω, E)) (wgt : C(Ω, ℂ)) (f : E → ℂ) (hf : IsSmoothFunction π f),
    ∃ g : S,
      (∀ᶠ y in 𝓝 (1 : E), (∫ z, wgt z * f (y * a z) ∂ν) = g.val (infinite F G (π y))) ∧
      ∀ D : U, (∀ z, coverEnvelopingValue hcalc (hf.rightTranslate hπ (a z)) D 1 = 0) →
        (Act D g).val 1 = 0

set_option maxHeartbeats 800000 in
/-- Integrating right translates differentiates under the integral at the identity
when the translated derivative values are given by a continuous function. -/
theorem coverLeftIntegratedSlice_evaluation
    (a : C(Ω, E)) (wgt : C(Ω, ℂ)) (f : E → ℂ) (hf : IsSmoothFunction π f) :
    ∃ g : S,
      (∀ᶠ y in 𝓝 (1 : E), (∫ z, wgt z * f (y * a z) ∂ν) = g.val (infinite F G (π y))) ∧
      ∀ (D : U) (v : C(Ω, ℂ)),
        (∀ z, coverEnvelopingValue hcalc (hf.rightTranslate hπ (a z)) D 1 = v z) →
        (Act D g).val 1 = ∫ z, wgt z * v z ∂ν := by
  by_cases hΩ : Nonempty Ω
  swap
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    refine ⟨0, ?_, fun D v _ => ?_⟩
    · filter_upwards with y
      rw [show (fun z => wgt z * f (y * a z)) = fun _ => 0 from funext fun z => isEmptyElim z,
        integral_zero]
      rfl
    · rw [show (fun z => wgt z * v z) = fun _ => 0 from funext fun z => isEmptyElim z,
        integral_zero, map_zero]
      rfl
  let := hΩ
  let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : IsManifold IG ∞ Ai := smoothIsManifold F G hsmooth
  obtain ⟨L, hL, hFix⟩ := hf.2.2
  choose s hs using hf.2.1
  let α (x : E) := infinite F G (π x)
  let j : C(Ω, Ai) :=
    ⟨fun z => α (a z), (infinite F G).continuous.comp (hπ.isCoveringMap.continuous.comp a.continuous)⟩
  let family (b : Ω) (q : Ai × Ai) := (s (a b)).val ((α (a b))⁻¹ * q.1 * q.2)
  have hFam (b : Ω) : ContMDiff ((IG).prod IG) 𝓘(ℝ, ℂ) ∞ (family b) :=
    ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp (s (a b)).property).comp
      ((contMDiff_const.mul contMDiff_fst).mul contMDiff_snd)
  have hLocal (b : Ω) : ∃ V : Set Ω, IsOpen V ∧ b ∈ V ∧
      ∃ U₀ ∈ 𝓝 (1 : E), ∀ z ∈ V, ∀ y ∈ U₀, f (y * a z) = family b (α y, j z) := by
    let c (p : E × Ω) := (a b)⁻¹ * (p.1 * a p.2)
    have hc : Continuous c := continuous_const.mul (continuous_fst.mul (a.continuous.comp continuous_snd))
    have hcb : c (1, b) = 1 := by simp [c]
    have hnear := (hc.tendsto' (1, b) 1 hcb) ((hs (a b)).eventually_apply_infinite hπ hL hFix)
    rw [nhds_prod_eq] at hnear
    obtain ⟨U₀, hU₀, V₀, hV₀, hprod⟩ := Filter.mem_prod_iff.mp hnear
    obtain ⟨V, hVV, hVo, hbV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨V, hVo, hbV, U₀, hU₀, fun z hz y hy => ?_⟩
    have he := hprod (show (y, z) ∈ U₀ ×ˢ V₀ from ⟨hy, hVV hz⟩)
    change f (a b * c (y, z)) = (s (a b)).val (α (c (y, z))) at he
    simpa only [c, α, family, j, ContinuousMap.coe_mk, mul_inv_cancel_left, map_mul, map_inv, mul_assoc]
      using he
  choose V hVo hV U₀ hU₀ hloc using hLocal
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun z _ => mem_iUnion.mpr ⟨z, hV z⟩)
  obtain ⟨k, hk, hkChoose⟩ := Langlands.Topology.exists_measurable_patch_choice
    V (fun b => (hVo b).measurableSet) (fun b _ => b) (fun _ => measurable_const) J
  have hkV (z : Ω) : k z ∈ J ∧ z ∈ V (k z) := by
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hJ (mem_univ z))
    obtain ⟨b', hb', hz, heq⟩ := hkChoose z ⟨b, hb, hzb⟩
    change k z = b' at heq
    rw [heq]
    exact ⟨hb', hz⟩
  let piece (b : Ω) := k ⁻¹' ({b} : Set Ω)
  have hmeas (b : Ω) : MeasurableSet (piece b) := hk (measurableSet_singleton b)
  have hdisj : (J : Set Ω).PairwiseDisjoint piece := by
    intro b hb c hc hbc
    refine Set.disjoint_left.mpr fun z hz hz' => hbc ?_
    exact (show k z = b from hz).symm.trans (show k z = c from hz')
  have hcover : (⋃ b ∈ J, piece b) = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_iUnion₂.mpr ⟨k z, (hkV z).1, rfl⟩
  let W := ⋂ b ∈ J, U₀ b
  have hW : W ∈ 𝓝 (1 : E) := (Filter.biInter_finset_mem J).2 fun b _ => hU₀ b
  have hglue {b : Ω} (hb : b ∈ J) {z : Ω} (hz : z ∈ piece b) {y : E} (hy : y ∈ W) :
      f (y * a z) = family b (α y, j z) := by
    have he : k z = b := hz
    exact hloc b z (he ▸ (hkV z).2) y (mem_iInter₂.mp hy b hb)
  let g (b : Ω) := compactIntegralPlotSmooth (H := smoothModel F d) hsmooth (ν.restrict (piece b))
    wgt j (family b) (hFam b)
  refine ⟨∑ b ∈ J, g b, ?_, fun D v hD => ?_⟩
  · filter_upwards [hW] with y hy
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∫ z, wgt z * f (y * a z) ∂ν) =
      ∑ b ∈ J, ∫ z in piece b, wgt z * family b (α y, j z) ∂ν
    have hint (b : Ω) : IntegrableOn (fun z => wgt z * f (y * a z)) (piece b) ν :=
      (wgt.continuous.mul (hf.1.comp (continuous_const.mul a.continuous)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ z in ⋃ b ∈ J, piece b, wgt z * f (y * a z) ∂ν := by rw [hcover, Measure.restrict_univ]
      _ = _ := by
        rw [integral_biUnion_finset J (fun b _ => hmeas b) hdisj (fun b _ => hint b)]
        refine Finset.sum_congr rfl fun b hb => setIntegral_congr_fun (hmeas b) fun z hz => ?_
        rw [hglue hb hz hy]
  · simp only [map_sum, Submodule.coe_sum, Finset.sum_apply]
    have hint : Integrable (fun z => wgt z * v z) ν :=
      (wgt.continuous.mul v.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum := integral_biUnion_finset J (fun b _ => hmeas b) hdisj
      (fun _ _ => hint.integrableOn)
    rw [hcover, Measure.restrict_univ] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [compactIntegralPlotSmooth_enveloping (H := smoothModel F d)]
    refine setIntegral_congr_fun (hmeas b) fun z hz => ?_
    let t := plotSmoothFamilySlice (H := smoothModel F d) hsmooth (family b) (hFam b) (j z)
    have ht : IsArchimedeanSlice π (fun y => f (y * a z)) 1 t.val :=
      IsArchimedeanSlice.of_eventually_apply_infinite (by
        filter_upwards [hW] with y hy
        change f (1 * y * a z) = family b (α y, j z)
        rw [one_mul]
        exact hglue hb hz hy)
    change wgt z * (Act D t).val 1 = wgt z * v z
    rw [← coverEnvelopingValue_of_slice hcalc hπ (hf.rightTranslate hπ (a z)) D ht, hD z]

theorem coverLeftIntegratedSlice : CoverLeftIntegratedSliceStatement hπ hsmooth hcalc ν := by
  intro a wgt f hf
  obtain ⟨g, hg, hD⟩ := coverLeftIntegratedSlice_evaluation hπ hsmooth hcalc ν a wgt f hf
  refine ⟨g, hg, fun D hz => ?_⟩
  simpa only [ContinuousMap.zero_apply, mul_zero, integral_zero] using hD D 0 hz

end Langlands.Covering.CentralCover
