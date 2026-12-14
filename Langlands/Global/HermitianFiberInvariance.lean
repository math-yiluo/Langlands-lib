import Langlands.Global.HermitianFrameSupport

/-! # Isometry invariance of the adelic Hermitian fibers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

open Filter RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic Langlands.Automorphic.CuspidalWhittaker

section Limit

variable {W : Type*} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [LocallyCompactSpace W] [MeasurableSpace W] [BorelSpace W] (ξ : Measure W)

omit [BorelSpace W] in
/-- Integrability of continuous compactly supported tests forces finite mass on compacts. -/
theorem finiteOnCompacts_of_test_integrable
    (h : ∀ f : W → ℂ, Continuous f → HasCompactSupport f → Integrable f ξ) :
    IsFiniteMeasureOnCompacts ξ := by
  constructor
  intro K hK
  obtain ⟨f,hf,_,hs,_⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
  have hi := h (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
    (hs.comp_left (show Complex.ofReal 0 = 0 from rfl))
  refine lt_of_le_of_lt (measure_mono ?_) (hi.measure_norm_ge_lt_top zero_lt_one)
  intro x hx
  change 1 ≤ ‖(f x : ℂ)‖
  simp [hf hx]

/-- Invariance of a continuous-test limit under a homeomorphism follows from
invariance of each approximating functional. -/
theorem measurePreserving_of_testLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    (F : ι → (W → ℂ) → ℂ) (T : W ≃ₜ W)
    (hl : ∀ f : W → ℂ, Continuous f → HasCompactSupport f → Integrable f ξ ∧
      Tendsto (fun i => F i f) l (nhds (∫ x, f x ∂ξ)))
    (he : ∀ i f, F i (f ∘ T) = F i f) : MeasurePreserving T ξ ξ := by
  have := finiteOnCompacts_of_test_integrable ξ (fun f hc hs => (hl f hc hs).1)
  have := IsFiniteMeasureOnCompacts.map ξ T
  refine ⟨T.continuous.measurable, Measure.ext_of_integral_eq_on_compactlySupported ?_⟩
  intro f
  let g : W → ℂ := fun x => f x
  have hc : Continuous g := Complex.continuous_ofReal.comp f.continuous
  have hs : HasCompactSupport g := f.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 from rfl)
  have ht := (hl (g ∘ T) (hc.comp T.continuous) (hs.comp_homeomorph T)).2
  simp only [he] at ht
  have hi := tendsto_nhds_unique ht (hl g hc hs).2
  rw [T.isClosedEmbedding.measurableEmbedding.integral_map]
  apply Complex.ofReal_injective
  simpa only [g, Function.comp_apply, integral_complex_ofReal] using hi

end Limit

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B)) (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
variable [IsSimpleRing B] {r : ℕ} (e : Basis (Fin r) ℚ (rationalLevels σ))

variable (U : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) ≃L[ℝ] (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B))
    (V : (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B) ≃ₜ+ (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B))
    (hU : ∀ x, realFrameValue σ a (U x) = realFrameValue σ a x)
    (hV : ∀ x, finiteFrameValue σ a (V x) = finiteFrameValue σ a x)

include hU hV in
/-- The nonvanishing test needed for Fourier inversion can be taken from any
lattice box, independently of the isometry. -/
theorem measurePreserving_splitFrameAction (ha : IsUnit (a : B)) :
    MeasurePreserving (splitFrameAction U V) (frameHaar b) (frameHaar b) := by
  let β := finBasis ℚ B
  let L := Submodule.span ℤ (range β)
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (finite_range β),
    eq_top_iff.mpr (β.span_eq.ge.trans (Submodule.span_mono Submodule.subset_span))⟩
  obtain ⟨φ,hφ⟩ := exists_frameBoxTest_one L
  obtain ⟨hc,hFc,hF⟩ := isFrameFourierBox b σ a L ha φ
  exact measurePreserving_splitFrameEquiv b σ a ha U V (splitFrameAction_pairing σ a U V hU hV)
    (frameBoxTest L φ) (hφ.trans_ne one_ne_zero) hc
    ⟨hc.measurable,L,inferInstance,φ,fun _ => le_rfl⟩ hFc hF

include hU hV in
/-- Periodized kernels depend only on the two Hermitian values. -/
theorem IsFrameKernelLimit.measurePreserving {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a e ξ m) (ha : IsUnit (a : B)) :
    MeasurePreserving (splitFrameAction U V) ξ ξ := by
  obtain ⟨k,_,ht⟩ := hl
  let : (atBot : Filter (LevelNeighborhood r)).NeBot := levelNeighborhood_neBot r
  let T := (splitFrameEquiv U V).toHomeomorph
  have hm := measurePreserving_splitFrameAction b σ a U V hU hV ha
  have he (z : Z) : frameLevelRow σ e a (T z) = frameLevelRow σ e a z := by
    change frameLevelRow σ e a (U z.1, V z.2) = _
    simp only [frameLevelRow, hU, hV]
  refine measurePreserving_of_testLimit ξ (l := atBot)
    (fun i f => m * frameKernelIntegral σ a e b f (k i)) T ht ?_
  intro i f
  congr 1
  let g := fun x => f x * periodization ℚ r (k i) (frameLevelRow σ e a x)
  have heq := T.isClosedEmbedding.measurableEmbedding.integral_map (μ := frameHaar b) g
  have hmap : (frameHaar b).map T = frameHaar b := hm.map_eq
  simp only [hmap, g, he] at heq
  exact heq.symm

/-- The product measure of a single rational Hermitian level on the ambient
space of adelic triples. -/
def adelicFrameFiber (i : rationalLevels σ) : Measure Z :=
  (frameMeasure σ a dx dw dy i).prod (ν i)

/-- The finite component alone singles out the rational value in the orbit sum. -/
theorem IsNormalizedFrameFamily.restrict_level (h : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (i : rationalLevels σ) :
    (adelicFrameMeasure σ a dx dw dy ν (fun _ => 1)).restrict
      {z : Z | finiteFrameValue σ a z.2 = finiteLevel σ i} =
      adelicFrameFiber σ a dx dw dy ν i := by
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts σ a e b
  let S := {z : Z | finiteFrameValue σ a z.2 = finiteLevel σ i}
  have hs : MeasurableSet S := (isClosed_eq ((continuous_finiteFrameValue σ a).comp continuous_snd)
    continuous_const).measurableSet
  let M := fun j => (frameMeasure σ a dx dw dy j).prod (ν j)
  have hm (j) : ∀ᵐ z ∂M j, finiteFrameValue σ a z.2 = finiteLevel σ j :=
    Measure.quasiMeasurePreserving_snd.ae (h.ae_level σ a e b j)
  simp only [adelicFrameMeasure, ENNReal.ofReal_one, one_smul]
  change (Measure.sum M).restrict S = M i
  rw [Measure.restrict_sum _ hs]
  ext E hA
  rw [Measure.sum_apply _ hA, tsum_eq_single i]
  · rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂M i, z ∈ S from hm i)]
  · intro j hji
    have hz : (M j).restrict S = 0 := by
      apply Measure.restrict_eq_zero.mpr
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hm j] with z hz
      exact fun he => hji (finiteLevel_injective σ (hz.symm.trans he))
    simp [hz]

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- Finiteness on compacts also holds across the boundary of the real chart. -/
theorem IsNormalizedFrameFamily.finite_fiber (h : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) : IsFiniteMeasureOnCompacts (adelicFrameFiber σ a dx dw dy ν i) := by
  obtain ⟨_,_,ht⟩ := h.kernelLimit σ a e b ha hσ hdiv (m := 1) zero_le_one
  have := finiteOnCompacts_of_test_integrable (adelicFrameMeasure σ a dx dw dy ν (fun _ => 1))
    (fun f hc hs => (ht f hc hs).1)
  rw [← h.restrict_level b σ a dx dw dy ν e i]
  infer_instance

include hU hV in
/-- The normalized product at every rational level is invariant under separate
real and finite isometries, including at the zero level. -/
theorem IsNormalizedFrameFamily.measurePreserving (h : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) :
    MeasurePreserving (splitFrameAction U V) (adelicFrameFiber σ a dx dw dy ν i)
      (adelicFrameFiber σ a dx dw dy ν i) := by
  have hl := h.kernelLimit σ a e b ha hσ hdiv (m := 1) zero_le_one
  have hm := hl.measurePreserving b σ a e U V hU hV ha
  let S := {z : Z | finiteFrameValue σ a z.2 = finiteLevel σ i}
  have hs : MeasurableSet S := (isClosed_eq ((continuous_finiteFrameValue σ a).comp continuous_snd)
    continuous_const).measurableSet
  have he : (splitFrameAction U V) ⁻¹' S = S := by
    ext z
    change finiteFrameValue σ a (V z.2) = _ ↔ finiteFrameValue σ a z.2 = _
    rw [hV]
  have hr := Measure.restrict_map (μ := adelicFrameMeasure σ a dx dw dy ν (fun _ => 1))
    hm.measurable hs
  rw [hm.map_eq, he] at hr
  rw [← h.restrict_level b σ a dx dw dy ν e i]
  exact ⟨hm.measurable,hr.symm⟩

end Langlands.Global.WeilSiegel
