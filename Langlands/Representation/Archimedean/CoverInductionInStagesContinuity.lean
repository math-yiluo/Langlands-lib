import Langlands.Representation.Archimedean.CoverInducedSectionTopology
import Langlands.Representation.Archimedean.CoverInductionInStagesCompact

/-!
# Continuity of induction in stages on a finite central cover

The compact right derivative coordinates of the induced map are bounded by
the corresponding translated Levi derivative coordinates.
-/

namespace Langlands.RealReductive.ParabolicPair

open Filter Langlands.Archimedean
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
  [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "τLevi" => τ.comp (coverMRefinementInclusion p h)
local notation "K" => R.coverMaximalCompact p
local notation "L" => P.zeroLevi.coverMaximalCompact q

private theorem continuous_refinedLeviTranslatedRightWord_of_compact
    [CompactSpace ↥(R.coverMaximalCompact p)] {η : (T).ComplexDual} (ν : P.ComplexDual)
    (v : List ↥R.lieAlgebra) (w : List ↥P.zeroLevi.lieAlgebra) :
    let : TopologicalSpace ↥(S.inducedSmooth p τ (refinementParameter h η ν)) :=
      coverInducedSectionTopology p S τ (refinementParameter h η ν)
    Continuous (fun z : ↥(S.inducedSmooth p τ (refinementParameter h η ν)) × K =>
      refinedLeviTranslatedRightWord p h τ hp ν v w z.1 z.2.val) := by
  intro
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  apply ContinuousMap.continuous_of_continuous_uncurry
  let A := ↥(S.inducedSmooth p τ (refinementParameter h η ν)) × K × L
  let j (l : L) : K := ⟨l.val.val, by
    have hl := l.property
    change q l.val ∈ P.zeroLevi.maximalCompact at hl
    rwa [P.zeroLevi_maximalCompact] at hl⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let x (z : A) : K := z.2.1 * j z.2.2
  have hx : Continuous x := (continuous_fst.comp continuous_snd).mul
    (hj.comp (continuous_snd.comp continuous_snd))
  let D (z : A) (u : List ↥R.lieAlgebra) :=
    iteratedRightDerivative (R.coverOneParameter p) u z.1.val
  have hD (u : List ↥R.lieAlgebra) : Continuous (fun z : A => D z u (x z).val) :=
    ((continuous_coverInducedSectionRightWord p S τ (refinementParameter h η ν) u).comp
      continuous_fst).eval hx
  let Ad (X : R.lieAlgebra) (z : A) := R.adjoint (p ((j z.2.2).val⁻¹)) X
  have hAd (X) : Continuous (Ad X) :=
    (continuous_coverAdjoint R p hp X).comp
      (continuous_subtype_val.comp (hj.comp (continuous_snd.comp continuous_snd))).inv
  change Continuous (fun z : (↥(S.inducedSmooth p τ (refinementParameter h η ν)) × K) × L =>
    D (z.1.1, z.1.2, z.2) (v.map (fun X => Ad X (z.1.1, z.1.2, z.2)) ++
      w.map P.zeroLeviLieInclusion) (x (z.1.1, z.1.2, z.2)).val)
  have hsub := continuous_coverRightWords_substitution R p hp D
    (fun z => (sectionRightWord_spec p S τ z.1).1)
    (fun z => (sectionRightWord_spec p S τ z.1).2) hD Ad hAd v [] (w.map P.zeroLeviLieInclusion)
  simpa only [List.nil_append, Function.comp_def] using hsub.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {η : (zeroLeviRefinement h).ComplexDual} (σ : P.coverM p →* (V →L[ℂ] V))
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup) (zeroLeviRefinement h)
      (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)
  (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
    J ((zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l F) = σ (show P.coverM p from l) (J F))

set_option maxHeartbeats 1000000 in
/-- The induced Levi map is continuous for the compact derivative topologies on sections. -/
theorem continuous_refinedLeviInducedMap (ν : P.ComplexDual) :
    Continuous[coverInducedSectionTopology p S τ (refinementParameter h η ν),
      coverInducedSectionTopology p P σ ν] (refinedLeviInducedMap p h τ hp ν σ J I hB hJ) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let A := ↥(S.inducedSmooth p τ (refinementParameter h η ν))
  let : TopologicalSpace A := coverInducedSectionTopology p S τ (refinementParameter h η ν)
  apply (continuous_coverInducedSectionTopology_iff p P σ).mpr
  intro w
  let M : A →ₗ[ℂ] C(K, V) := (coverInducedSectionRightWord p P σ ν w).comp
    (refinedLeviInducedMap p h τ hp ν σ J I hB hJ)
  let U (F : A) : C(K, I → C(L, W)) :=
    ⟨fun k i => refinedLeviTranslatedRightWord p h τ hp ν w i.val F k.val,
      continuous_pi fun i =>
        (refinedLeviTranslatedRightWord p h τ hp ν w i.val F).continuous.comp continuous_subtype_val⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun i => continuous_refinedLeviTranslatedRightWord_of_compact p h τ hp ν w i.val
  have hU₀ : U 0 = 0 := by
    have hz (u : List ↥R.lieAlgebra) :
        iteratedRightDerivative (R.coverOneParameter p) u (0 : E → W) = 0 := by
      induction u with
      | nil => rfl
      | cons X u ih =>
        funext g
        simp [iteratedRightDerivative, RealReductive.rightDerivative, ih]
    ext k i l
    change iteratedRightDerivative (R.coverOneParameter p) _ (0 : E → W) _ = 0
    rw [hz]
    rfl
  have hbound (F : A) : ‖M F‖ ≤ max C 0 * ‖U F‖ := by
    refine ((M F).norm_le (mul_nonneg (le_max_right _ _) (norm_nonneg _))).mpr fun k => ?_
    calc
      ‖M F k‖ ≤ C * ‖U F k‖ :=
        (refinedLeviSectionQuotient_smooth_bound p h τ hp ν J I hB F).2 w k.val
      _ ≤ max C 0 * ‖U F k‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * ‖U F‖ :=
        mul_le_mul_of_nonneg_left ((U F).norm_coe_le_norm k) (le_max_right _ _)
  change Continuous M
  refine continuous_iff_continuousAt.mpr fun F => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hsub : Continuous (fun F' : A => F' - F) := by
    apply (continuous_coverInducedSectionTopology_iff p S τ).mpr
    intro u
    have hf : Continuous (fun F' : A =>
        coverInducedSectionRightWord p S τ (refinementParameter h η ν) u F' -
          coverInducedSectionRightWord p S τ (refinementParameter h η ν) u F) :=
      (continuous_coverInducedSectionRightWord p S τ (refinementParameter h η ν) u).sub
        (continuous_const (y := coverInducedSectionRightWord p S τ _ u F))
    simpa only [map_sub] using hf
  have ht : Tendsto (fun F' : A => max C 0 * ‖U (F' - F)‖) (𝓝 F) (𝓝 0) := by
    have hf : Continuous (fun F' : A => max C 0 * ‖U (F' - F)‖) :=
      (continuous_const (y := max C 0)).mul (hU.comp hsub).norm
    simpa only [sub_self, hU₀, norm_zero, mul_zero] using
      hf.continuousAt (x := F) |>.tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun F' => ?_) ht
  rw [dist_eq_norm, ← map_sub]
  exact hbound (F' - F)

set_option maxHeartbeats 1000000 in
/-- The parameter-independent map on compact pictures is continuous. -/
theorem continuous_refinedLeviCompactMap :
    Continuous (refinedLeviCompactMap p h τ hp σ J I hB hJ) := by
  let toSource : S.inducedSmooth p τ 0 → InducedFamilyCompactPicture p S τ :=
    (inducedCompactRestriction p S τ 0).rangeRestrict
  let toTarget : P.inducedSmooth p σ 0 → InducedFamilyCompactPicture p P σ :=
    (inducedCompactRestriction p P σ 0).rangeRestrict
  let hS := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  let twist := twistInducedSection p S τ hp hS 0 (refinementParameter h η 0)
  let : TopologicalSpace ↥(S.inducedSmooth p τ 0) := coverInducedSectionTopology p S τ 0
  let : TopologicalSpace ↥(S.inducedSmooth p τ (refinementParameter h η 0)) :=
    coverInducedSectionTopology p S τ (refinementParameter h η 0)
  let : TopologicalSpace ↥(P.inducedSmooth p σ 0) := coverInducedSectionTopology p P σ 0
  change Continuous[TopologicalSpace.coinduced toSource (coverInducedSectionTopology p S τ 0),
    inferInstance] _
  apply continuous_coinduced_dom.mpr
  have hToTarget : Continuous[coverInducedSectionTopology p P σ 0, inferInstance] toTarget :=
    continuous_coinduced_rng
  have hTwist := continuous_twistInducedSection p S τ hp hS 0 (refinementParameter h η 0)
  have hMap := continuous_refinedLeviInducedMap p h τ hp σ J I hB hJ 0
  refine (hToTarget.comp (hMap.comp hTwist)).congr ?_
  intro F
  apply Subtype.ext
  exact refinedLeviCompactMap_realizes p h τ hp σ J I hB hJ 0
    (F := twist F) (v := toSource F) (inducedCompactRestriction_twist p S τ hp hS 0 _ F)

/-- The continuous linear map on compact pictures induced by the Levi intertwiner. -/
noncomputable def refinedLeviCompactContinuousMap :
    InducedFamilyCompactPicture p S τ →L[ℂ] InducedFamilyCompactPicture p P σ :=
  ⟨refinedLeviCompactMap p h τ hp σ J I hB hJ,
    continuous_refinedLeviCompactMap p h τ hp σ J I hB hJ⟩

end Langlands.RealReductive.ParabolicPair
