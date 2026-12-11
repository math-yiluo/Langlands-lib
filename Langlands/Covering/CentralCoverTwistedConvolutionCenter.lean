import Langlands.Covering.CentralCoverParabolicConvolution
import Langlands.Covering.CentralCoverLeviCenterAnnihilation
import Langlands.Covering.CentralCoverLeftIntegratedSlices

/-! # Preservation of the ambient central annihilator under transported convolution -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsAffine M.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iV : V ⟶ P) (l : M ⟶ P)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d m : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (hM : SmoothOfRelativeDimension m M.X.hom)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "Mi" => InfiniteAdelicGroupPoints F M
local notation "Z" => AdelicEnvelopingCenter F G hG
local notation "Act" => plotSmoothEnvelopingAction F G hG hcG
local notation "Rad" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ p))
local notation "μ" => coverHaarMeasure hπ

private theorem envelopingAtOne_eq_of_pullbackGerm (j : M ⟶ G)
    {a b : InfinitePlotSmoothFunctions F G}
    (h : (plotSmoothPullback j a).val =ᶠ[𝓝 (1 : Mi)] (plotSmoothPullback j b).val)
    (D : AdelicEnvelopingAlgebra F M hM) :
    (Act (pointEnvelopingMap F hM hG j D) a).val 1 =
      (Act (pointEnvelopingMap F hM hG j D) b).val 1 := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) Ai :=
    LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F M hM
  let : LieGroup 𝓘(ℝ, smoothModel F m) (minSmoothness ℝ 3) Mi :=
    LieGroup.of_le (n := ∞) (by simp)
  let hcM := adelicDifferentialCommutator_of_smooth F M hM
  have hPull (g : InfinitePlotSmoothFunctions F G) :
      (Act (pointEnvelopingMap F hM hG j D) g).val 1 =
        (plotSmoothEnvelopingAction F M hM hcM D (plotSmoothPullback j g)).val 1 := by
    have he := congrArg (fun s : InfinitePlotSmoothFunctions F M => s.val 1)
      (pointPullback_envelopingAction hM hG hcM hcG j D g)
    change (Act (pointEnvelopingMap F hM hG j D) g).val
      (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) 1) = _ at he
    rwa [map_one] at he
  rw [hPull, hPull]
  exact (plotSmoothEnvelopingAction_eventuallyEq hcM D h).eq_of_nhds

include hπ in
private theorem pullbackGerm_eq_of_coverLevi_lift (j : M ⟶ G)
    {a b : InfinitePlotSmoothFunctions F G}
    (h : ∀ᶠ y in 𝓝 (1 : E), ∀ z : Mi,
      π y = map F M G j (ofInfinite F M z) →
        a.val (infinite F G (π y)) = b.val (infinite F G (π y))) :
    (plotSmoothPullback j a).val =ᶠ[𝓝 (1 : Mi)] (plotSmoothPullback j b).val := by
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have hOne : o (1 : E) = 1 := (congrFun hπo 1).symm.trans (map_one π)
  have hTarget : 1 ∈ o.target := hOne ▸ o.map_source ho
  have hInv : o.symm 1 = 1 := by rw [← hOne, o.left_inv ho]
  let inc (z : Mi) := map F M G j (ofInfinite F M z)
  have hInc : Tendsto inc (𝓝 (1 : Mi)) (𝓝 1) :=
    ((map F M G j).continuous.comp (ofInfinite F M).continuous).tendsto' 1 1 (by
      change map F M G j (ofInfinite F M 1) = 1
      rw [map_one, map_one])
  let lift (z : Mi) := o.symm (inc z)
  have hLift : Tendsto lift (𝓝 (1 : Mi)) (𝓝 1) := by
    change Tendsto (o.symm ∘ inc) (𝓝 (1 : Mi)) (𝓝 1)
    simpa only [hInv] using (o.continuousAt_symm hTarget).tendsto.comp hInc
  filter_upwards [hInc (o.open_target.mem_nhds hTarget), hLift h] with z hz hlocal
  have hProj : π (lift z) = inc z := by
    rw [congrFun hπo (lift z)]
    exact o.right_inv hz
  specialize hlocal z hProj
  rw [hProj, show inc z = map F M G j (ofInfinite F M z) from rfl, map_ofInfinite,
    infinite_ofInfinite] at hlocal
  exact hlocal

/-- Every ambient central operator annihilating the input also annihilates the
smooth transported convolution on the radical-invariant covering quotient. -/
def CoverTwistedConvolutionCenterStatement : Prop :=
  have := ‹IsAffine V.X.left›;
  have := ‹IsAffine M.X.left›;
  IsConnectedReductive G → IsParabolicSubgroup p →
  LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l →
  IsIso (subgroupMultiplication l iV) →
  ∀ (jV : Rad →* E), Continuous jV → (∀ a, π (jV a) = a.val) →
  ∀ (h : E → ℂ) (hh : IsCoverTestFunction π h) (lam : ComplexCharacterParameter F P)
    (f : C(E, ℂ)) (hf : IsSmoothFunction π f),
    (∀ a : Rad, ∀ x, f (jV a * x) = f x) →
    ∀ hw : IsSmoothFunction π (coverTwistedConvolutionEnd hK hπ hG hcG hh lam f),
    ∀ z : Z, (∀ x, coverEnvelopingValue hcG hf z.val x = 0) →
      ∀ x, coverEnvelopingValue hcG hw z.val x = 0

set_option maxHeartbeats 800000 in
theorem coverTwistedConvolutionCenter :
    CoverTwistedConvolutionCenterStatement iV l hK hπ hG hcG := by
  intro hGr hp hV hl hmul jV hjV hjVπ h hh lam f hf hLeft hw z hZero x
  let hM := hl.isConnectedReductive.smoothDimension_spec
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let w := coverTwistedConvolutionEnd hK hπ hG hcG hh lam f
  have hRadProj (a : Rad) : ∃ q : AdelicGroupPoints F P, π (jV a) = map F P G p q := by
    obtain ⟨b, hb⟩ := adelicPoints_range_le_parabolicUnipotentImage F p iV a.property
    refine ⟨map F V P iV b, ?_⟩
    rw [hjVπ, ← map_comp_apply_of_hom iV]
    exact hb.symm
  have hLeftW (a : Rad) (y : E) : w (jV a * y) = w y :=
    isLeftInvariantUnder_coverTwistedConvolutionEnd hK hπ hG hcG
      (Γ := jV.range) (by rintro _ ⟨b, rfl⟩; exact hRadProj b) hh lam
      (by rintro _ ⟨b, rfl⟩; exact hLeft b) (jV a) ⟨a, rfl⟩ y
  obtain ⟨projection, _, hCompare⟩ := coverLeviCenterComparison F G P M V p iV l hGr hp hV hl
    hmul d _ hG hM hcG E π hπ jV hjV hjVπ
  let D := pointEnvelopingMap F hM hG (l ≫ p) (projection z).val
  have hLeftRt (b : E) (a : Rad) (y : E) : f ((jV a * y) * b) = f (y * b) := by
    rw [mul_assoc, hLeft]
  have hD (b : E) : coverEnvelopingValue hcG (hf.rightTranslate hπ b) D 1 = 0 := by
    rw [show coverEnvelopingValue hcG (hf.rightTranslate hπ b) D 1 =
        coverEnvelopingValue hcG (hf.rightTranslate hπ b) z.val 1 from
      hCompare _ _ (hLeftRt b) z,
      coverEnvelopingValue_rightTranslate_center hcG hGr hπ hf, hZero]
  let wRt := hw.rightTranslate hπ x
  have hwCompare : coverEnvelopingValue hcG wRt D 1 = coverEnvelopingValue hcG hw z.val x := by
    rw [show coverEnvelopingValue hcG wRt D 1 = coverEnvelopingValue hcG wRt z.val 1 from
      hCompare _ _ (fun a y => by change w ((jV a * y) * x) = w (y * x); rw [mul_assoc, hLeftW]) z,
      coverEnvelopingValue_rightTranslate_center hcG hGr hπ hw, one_mul]
  rw [← hwCompare]
  let T := tsupport h
  have hTc : IsCompact T := hh.2.1.isCompact
  have hTm : MeasurableSet T := hTc.isClosed.measurableSet
  let : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  let ν := (μ).comap (Subtype.val : T → E)
  let : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [(MeasurableEmbedding.subtype_coe hTm).comap_apply, image_univ, Subtype.range_coe]
    exact hTc.measure_lt_top⟩
  let k := coverParabolicFibreKernel hK (π := π) h lam x
  have hk : Continuous k := hh.1.1.mul
    (((hK.continuous_heightPower lam).comp
      (hπ.isCoveringMap.continuous.comp (continuous_const.mul continuous_id))).div_const _)
  let a : C(T, E) := ⟨fun t => x * t.val, continuous_const.mul continuous_subtype_val⟩
  let wt : C(T, ℂ) := ⟨fun t => k t.val, hk.comp continuous_subtype_val⟩
  obtain ⟨b, hb, hbZero⟩ := coverLeftIntegratedSlice hπ hG hcG ν a wt f hf
  obtain ⟨g, hg⟩ := wRt.2.1 1
  rw [coverEnvelopingValue_of_slice hcG hπ wRt D hg]
  suffices he : (Act D g).val 1 = (Act D b).val 1 by
    rw [he]
    exact hbZero D (fun t => hD (a t))
  apply envelopingAtOne_eq_of_pullbackGerm hG hcG hM (l ≫ p) _ (projection z).val
  apply pullbackGerm_eq_of_coverLevi_lift hπ (l ≫ p)
  obtain ⟨L, hL, hFix⟩ := wRt.2.2
  filter_upwards [hb, hg.eventually_apply_infinite hπ hL hFix] with y hyb hyg t ht
  have htP : π y = map F P G p (map F M P l (ofInfinite F M t)) := by
    rwa [← map_comp_apply_of_hom l]
  have hIntegral : w (y * x) = ∫ s : T, wt s * f (y * a s) ∂ν := by
    rw [show w (y * x) = ∫ s, k s * f (y * (x * s)) ∂μ from
      coverTwistedConvolutionEnd_parabolic_mul hK hπ hG hcG hh lam f htP x]
    change _ = ∫ s : T, k s.val * f (y * (x * s.val)) ∂ν
    rw [integral_subtype_comap hTm (fun s => k s * f (y * (x * s)))]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    simp only [k, coverParabolicFibreKernel, image_eq_zero_of_notMem_tsupport hs, zero_mul]
  exact ((show w (y * x) = g.val (infinite F G (π y)) by simpa only [one_mul] using hyg).symm.trans
    hIntegral).trans hyb

end Langlands.Covering.CentralCover
