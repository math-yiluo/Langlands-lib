import Langlands.Representation.Archimedean.CoverInducedSchwartzIntegral
import Langlands.Representation.Archimedean.CoverInductionInStagesIntertwining
import Langlands.Representation.Archimedean.CoverSchwartzPreimagesTransfer
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Integrated action under induction in stages -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Filter Langlands.Archimedean MeasureTheory Multiplicative Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem integrable_integral_map_of_coordinates {α A B V : Type*} [MeasurableSpace α]
    [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (μ : Measure α) (e : A →ₗ[ℂ] B) (J : A →ₗ[ℂ] V) {C : ℝ}
    (hB : ∀ a, ‖J a‖ ≤ C * ‖e a‖) (u : α → A) (a : A)
    (hu : Integrable (fun g => e (u g)) μ) (ha : (∫ g, e (u g) ∂μ) = e a) :
    Integrable (fun g => J (u g)) μ ∧ (∫ g, J (u g) ∂μ) = J a := by
  let L := e.range.topologicalClosure
  let : CompleteSpace L := e.range.isClosed_topologicalClosure.completeSpace_coe
  let eL := e.codRestrict L (fun v => e.range.le_topologicalClosure (e.mem_range_self v))
  have hDense : DenseRange eL := by
    change DenseRange (Set.inclusion e.range.le_topologicalClosure ∘ Set.rangeFactorization e)
    exact ((denseRange_inclusion_iff e.range.le_topologicalClosure).2 (by rfl)).comp
      Set.rangeFactorization_surjective.denseRange
      (continuous_inclusion e.range.le_topologicalClosure)
  let T := J.extendOfNorm eL
  have hT (v : A) : T (eL v) = J v := LinearMap.extendOfNorm_eq hDense ⟨C, hB⟩ v
  let i : L →L[ℂ] B := L.subtypeL
  have hi : Isometry i := isometry_subtype_coe
  have huL : Integrable (fun g => eL (u g)) μ :=
    (hi.lipschitzWith.integrable_comp_iff_of_antilipschitz hi.antilipschitzWith (map_zero i)).mp hu
  have hIntegral : (∫ g, eL (u g) ∂μ) = eL a := Subtype.ext (calc
    i (∫ g, eL (u g) ∂μ) = ∫ g, i (eL (u g)) ∂μ := (i.integral_comp_comm huL).symm
    _ = i (eL a) := ha)
  refine ⟨?_, ?_⟩
  · simpa only [hT] using T.integrable_comp huL
  · calc
      _ = ∫ g, T (eL (u g)) ∂μ := by simp only [hT]
      _ = _ := by rw [T.integral_comp_comm huL, hIntegral, hT]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
  [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "τLevi" => τ.comp (coverMRefinementInclusion p h)
local notation "K" => R.coverMaximalCompact p
local notation "L" => P.zeroLevi.coverMaximalCompact q

variable {η : (zeroLeviRefinement h).ComplexDual} (ν : P.ComplexDual)

omit [CompleteSpace W] [CompactSpace ↥(P.zeroLevi.coverMaximalCompact
  (subgroupCover p P.zeroLeviSubgroup))] in
private theorem iteratedRightDerivative_restrictRefinedSectionToLevi
    (F : S.inducedSmooth p τ (refinementParameter h η ν))
    (a : E) (w : List ↥P.zeroLevi.lieAlgebra) (l : P.zeroLeviSubgroup.comap p) :
    iteratedRightDerivative (P.zeroLevi.coverOneParameter q) w
      (restrictRefinedSectionToLevi p h τ hp η ν a F).val l =
    iteratedRightDerivative (R.coverOneParameter p) (w.map P.zeroLeviLieInclusion) F.val
      (a * l.val) := by
  induction w generalizing l with
  | nil => rfl
  | cons X w ih =>
      change deriv (fun t : ℝ => iteratedRightDerivative (P.zeroLevi.coverOneParameter q) w
        (restrictRefinedSectionToLevi p h τ hp η ν a F).val
        (l * P.zeroLevi.coverOneParameter q X (ofAdd t))) 0 = _
      simp only [ih, Subgroup.coe_mul, P.coe_zeroLevi_coverOneParameter p hp, ← mul_assoc]
      exact ((sectionRightWord_spec p S τ F).2 (P.zeroLeviLieInclusion X)
        (w.map P.zeroLeviLieInclusion) (a * l.val)).deriv

omit [CompleteSpace W] in
private theorem refinedLeviTranslatedRightWord_nil
    (F : S.inducedSmooth p τ (refinementParameter h η ν)) (a : E)
    (w : List ↥P.zeroLevi.lieAlgebra) :
    coverInducedSectionRightWord q T τLevi η w (restrictRefinedSectionToLevi p h τ hp η ν a F) =
      refinedLeviTranslatedRightWord p h τ hp ν [] w F a := by
  ext l
  exact iteratedRightDerivative_restrictRefinedSectionToLevi p h τ hp ν F a w l.val

section Integral

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)
  (f : CoverSchwartzSpace R p μ) (F : S.inducedSmooth p τ (refinementParameter h η ν))
  (hF : HasCoverInducedSectionDerivativeGrowth p S τ F)

include hF in
omit [CompleteSpace W] in
private theorem integrable_refinedLeviTranslatedRightWord (x : E) (w : List ↥P.zeroLevi.lieAlgebra) :
    Integrable (fun g : E => f.val g • refinedLeviTranslatedRightWord p h τ hp ν [] w F (g⁻¹ * x)) μ := by
  let U := refinedLeviTranslatedRightWord p h τ hp ν [] w F
  have hc : Continuous (fun g : E => f.val g • U (g⁻¹ * x)) :=
    (continuous_coverSchwartzValue p μ f).smul (U.continuous.comp (continuous_inv.mul continuous_const))
  let scale := coverAlgebraicScale R p
  have hScale : Continuous (fun l : L => scale (x * l.val.val)) :=
    (R.continuous_coverAlgebraicScale p hp).comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hScale.continuousOn
  let bound := max 1 B
  have hbound (l : L) : scale (x * l.val.val) ≤ bound :=
    (le_abs_self _).trans ((hB l (mem_univ l)).trans (le_max_right _ _))
  obtain ⟨C, hC, m, hgrowth⟩ := hF (w.map P.zeroLeviLieInclusion)
  have hmajor := (coverSchwartzWeightedNorm_integrable_and_eq p μ f m).1.const_mul (C * bound ^ m)
  have hnonneg (g : E) : 0 ≤ (C * bound ^ m) * (scale g ^ m * ‖f.val g‖) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans (le_max_left 1 B)) m))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_coverAlgebraicScale R p g)) m)
        (norm_nonneg _))
  apply hmajor.mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun g => (ContinuousMap.norm_le _ (hnonneg g)).mpr fun l => ?_
  change ‖f.val g • iteratedRightDerivative (R.coverOneParameter p)
    (w.map P.zeroLeviLieInclusion) F.val ((g⁻¹ * x) * l.val.val)‖ ≤ _
  rw [mul_assoc]
  exact norm_coverSchwartzOrbit_le_of_growth p μ f m hC hgrowth g _ (hbound l)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup) (zeroLeviRefinement h)
      (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)

include hB in
set_option maxHeartbeats 1000000 in
/-- The pointwise induction-in-stages formula passes through the Schwartz
integral when the Levi map is bounded in finitely many compact derivative norms. -/
theorem integrable_refinedLeviSectionQuotient (x : E) :
    Integrable (fun g : E => f.val g • refinedLeviSectionQuotient p h τ hp ν J F (g⁻¹ * x)) μ ∧
      (∫ g : E, f.val g • refinedLeviSectionQuotient p h τ hp ν J F (g⁻¹ * x) ∂μ) =
        refinedLeviSectionQuotient p h τ hp ν J (coverInducedSchwartzIntegral p S τ μ f F (hp := hp) hF) x := by
  let e := LinearMap.pi fun i : I => coverInducedSectionRightWord q T τLevi η i.val
  let u (g : E) := f.val g • restrictRefinedSectionToLevi p h τ hp η ν (g⁻¹ * x) F
  let Fint := coverInducedSchwartzIntegral p S τ μ f F (hp := hp) hF
  let a := restrictRefinedSectionToLevi p h τ hp η ν x Fint
  have hCoord (g : E) (i : I) :
      e (u g) i = f.val g • refinedLeviTranslatedRightWord p h τ hp ν [] i.val F (g⁻¹ * x) := by
    change coverInducedSectionRightWord q T τLevi η i.val
      (f.val g • restrictRefinedSectionToLevi p h τ hp η ν (g⁻¹ * x) F) = _
    rw [map_smul, refinedLeviTranslatedRightWord_nil]
  have hi : Integrable (fun g => e (u g)) μ := integrable_pi_iff.mpr fun i => by
    simpa only [hCoord] using integrable_refinedLeviTranslatedRightWord p h τ hp ν μ f F hF x i.val
  have ha : (∫ g, e (u g) ∂μ) = e a := by
    funext i
    ext l
    let ev : (I → C(L, W)) →L[ℂ] W :=
      (ContinuousMap.evalCLM ℂ (M := W) l).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => C(L, W)) i)
    change ev (∫ g, e (u g) ∂μ) = coverInducedSectionRightWord q T τLevi η i.val a l
    rw [← ev.integral_comp_comm hi]
    change (∫ g, e (u g) i l ∂μ) = _
    simp only [hCoord]
    change (∫ g, f.val g • iteratedRightDerivative (R.coverOneParameter p)
      (i.val.map P.zeroLeviLieInclusion) F.val ((g⁻¹ * x) * l.val.val) ∂μ) =
      iteratedRightDerivative (P.zeroLevi.coverOneParameter q) i.val a.val l.val
    simp only [mul_assoc]
    exact ((iteratedRightDerivative_restrictRefinedSectionToLevi p h τ hp ν Fint x i.val l.val).trans
      (iteratedRightDerivative_coverInducedSchwartzIntegral p S τ μ f F (hp := hp) hF
        (i.val.map P.zeroLeviLieInclusion) (x * l.val.val))).symm
  obtain ⟨hInt, heq⟩ := integrable_integral_map_of_coordinates μ e J hB u a hi ha
  have hJ (g : E) : J (u g) = f.val g • refinedLeviSectionQuotient p h τ hp ν J F (g⁻¹ * x) :=
    J.map_smul _ _
  refine ⟨by simpa only [hJ] using hInt, ?_⟩
  change _ = J a
  simpa only [hJ] using heq

end Integral

variable [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup) (zeroLeviRefinement h)
      (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)
  (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
    J ((zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l F) = σ (show P.coverM p from l) (J F))

/-- In the compact picture, the induced Levi map carries the integrated
source action to the integrated target action. -/
theorem refinedLeviCompactMap_integrated [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {f : CoverSchwartzSpace R p μ} {F : S.inducedSmooth p τ (refinementParameter h η ν)}
    {v : InducedFamilyCompactPicture p S τ}
    (hI : IsIntegratedInducedFamilyAction p S τ μ f F v) :
    IsIntegratedInducedFamilyAction p P σ μ f (refinedLeviInducedMap p h τ hp ν σ J I hB hJ F)
      (refinedLeviCompactMap p h τ hp σ J I hB hJ v) := by
  have hF := hasCoverInducedSectionDerivativeGrowth_of_minimal p S τ (hp := hp)
    ((isMinimal_iff_isMinimalParabolicPair S).mp h.1) F
  let Fint := coverInducedSchwartzIntegral p S τ μ f F (hp := hp) hF
  have hReal : RealizesInducedFamilyVector p S τ Fint v := funext fun k => (hI k).2
  have hTarget := refinedLeviCompactMap_realizes p h τ hp σ J I hB hJ ν hReal
  intro k
  obtain ⟨hi, he⟩ := integrable_refinedLeviSectionQuotient p h τ hp ν μ f F hF J I hB k.val
  exact ⟨hi, he.trans (congrFun hTarget k)⟩

/-- A bounded Levi intertwiner with a fixed continuous section of its compact
map gives the split quotient of normalized induced families. -/
def refinedLeviFamilyQuotient
    (sec : InducedFamilyCompactPicture p P σ →L[ℂ] InducedFamilyCompactPicture p S τ)
    (hsec : ∀ v, refinedLeviCompactMap p h τ hp σ J I hB hJ (sec v) = v) :
    CoverInducedFamilyQuotient p S P τ σ where
  parameter := refinementParameter h η
  compactIntertwiner := refinedLeviCompactIntertwiner p h τ hp σ J I hB hJ
  continuous_compactIntertwiner := continuous_refinedLeviCompactMap p h τ hp σ J I hB hJ
  compactSection := sec
  compactSection_rightInverse := hsec
  mapSection ν := refinedLeviInducedMap p h τ hp ν σ J I hB hJ
  realizes_mapSection := refinedLeviCompactMap_realizes p h τ hp σ J I hB hJ _
  integrated_mapSection μ _ := refinedLeviCompactMap_integrated p h τ hp _ σ J I hB hJ μ

end Langlands.RealReductive.ParabolicPair
