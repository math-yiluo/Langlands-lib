import Langlands.Global.HermitianShiftPoisson
import Langlands.Global.HermitianThetaComparison

/-! # From lattice box bounds to row tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic RationalRealAdelicPoints

local notation "Af" => FiniteAdeles ℚ

/-- The rational infinite component in the mixed real and complex model. -/
def realMixedEquiv : ℝ ≃ₗ[ℝ] mixedEmbedding.mixedSpace ℚ :=
  let e := infiniteRealContinuousAlgEquiv.toAlgEquiv.toRingEquiv.trans
    (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ)
  have he : Continuous e := (continuous_infiniteAdeleCoordinates ℚ).comp
    infiniteRealContinuousAlgEquiv.continuous
  { e.toAddEquiv with map_smul' := map_real_smul e he }

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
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
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩

/-- Real coordinates used by the row Schwartz space. -/
def archFrameRow : X ≃L[ℝ] ArchRow ℚ d :=
  ((extendedFrameBasis b ℝ).equivFun.trans
    (LinearEquiv.piCongrRight fun _ : Fin d => realMixedEquiv)).toContinuousLinearEquiv

/-- The finite tuple of coordinates of a triple. -/
def finiteFrameRow : Xf ≃ₜ FinRow ℚ d :=
  let e := (extendedFrameBasis b Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

theorem frameRow_arch (x : Z) :
    archimedeanCoordinates ℚ d (frameRow b x) = archFrameRow b x.1 := rfl

theorem frameRow_finite (x : Z) :
    finiteCoordinates ℚ d (frameRow b x) = finiteFrameRow b x.2 := rfl

private theorem clopen_locallyConstant {Y : Type} [TopologicalSpace Y] {s : Set Y}
    (hs : IsClopen s) : IsLocallyConstant (s.indicator fun _ => (1 : ℂ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [hs.2.mem_nhds hx] with y hy
    rw [indicator_of_mem hy, indicator_of_mem hx]
  · filter_upwards [hs.1.isOpen_compl.mem_nhds hx] with y hy
    rw [indicator_of_notMem hy, indicator_of_notMem hx]

/-- A real Schwartz function cut off on a finite compact open set. -/
def compactOpenFrameTest (K : Set Xf) (φ : SchwartzMap X ℂ) : Z → ℂ :=
  (Prod.snd ⁻¹' K).indicator (φ ∘ Prod.fst)

theorem isPureSchwartzBruhat_compactOpenFrameTest (K : Set Xf) (hk : IsCompact K) (hu : IsOpen K)
    (φ : SchwartzMap X ℂ) : IsPureSchwartzBruhat ℚ d (frameRowTest b (compactOpenFrameTest K φ)) := by
  let S := finiteFrameRow b '' K
  have hK : IsCompact S := hk.image (finiteFrameRow b).continuous
  have ho : IsOpen S := (finiteFrameRow b).isOpenMap _ hu
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archFrameRow b).symm φ,
    S.indicator (fun _ => 1), clopen_locallyConstant ⟨hK.isClosed, ho⟩,
    HasCompactSupport.of_support_subset_isCompact hK support_indicator_subset, ?_⟩
  funext X₀
  obtain ⟨x, rfl⟩ := (frameRow b).surjective X₀
  rw [frameRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply, frameRow_arch,
    frameRow_finite, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  have hS : finiteFrameRow b x.2 ∈ S ↔ x.2 ∈ K :=
    (finiteFrameRow b).injective.mem_set_image
  by_cases hx : x.2 ∈ K <;> simp [compactOpenFrameTest, indicator, hS, hx]

theorem isPureSchwartzBruhat_frameBoxTest (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (φ : SchwartzMap X ℂ) : IsPureSchwartzBruhat ℚ d (frameRowTest b (frameBoxTest L φ)) :=
  isPureSchwartzBruhat_compactOpenFrameTest b (frameBox L) (frameBox_compact_open L).1
    (frameBox_compact_open L).2 φ

theorem isFrameRowTest_of_majorant (f g : Z → ℂ) (hc : Continuous f)
    (hg : IsPureSchwartzBruhat ℚ d (frameRowTest b g)) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    IsFrameRowTest b f := by
  obtain ⟨-, hi, c, hn, hs, hd⟩ := isPureSchwartzBruhat_properties ℚ d hg
  have h' (x) : ‖frameRowTest b f x‖ ≤ ‖frameRowTest b g x‖ := h _
  refine ⟨hc, (integrable_frameRowTest_iff b f).mp ?_, c, hn, ?_, ?_⟩
  · exact hi.mono (hc.comp (frameRow b).symm.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall h')
  · intro x hx
    exact hs x (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le (h' x)))
  · intro n
    obtain ⟨C, hC⟩ := hd n
    exact ⟨C, fun x => (mul_le_mul_of_nonneg_left (h' x) (by positivity)).trans (hC x)⟩

theorem isFrameRowTest_of_box (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f) :
    IsFrameRowTest b f := by
  obtain ⟨-, L, hL, φ, hφ⟩ := hf
  exact isFrameRowTest_of_majorant b f _ hc (isPureSchwartzBruhat_frameBoxTest b L φ) hφ

/-- The row test bounds persist under independent real linear and finite
topological changes of variables. -/
theorem isFrameRowTest_of_box_comp (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (U : X ≃L[ℝ] X) (V : Xf ≃ₜ Xf) :
    IsFrameRowTest b (fun x => f (U x.1, V x.2)) := by
  obtain ⟨-, L, hL, φ, hφ⟩ := hf
  let K := V ⁻¹' frameBox L
  have hk : IsCompact K := V.isCompact_preimage.mpr (frameBox_compact_open L).1
  have hu : IsOpen K := (frameBox_compact_open L).2.preimage V.continuous
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ
  refine isFrameRowTest_of_majorant b _ (compactOpenFrameTest K ψ)
    (hc.comp (U.continuous.prodMap V.continuous))
    (isPureSchwartzBruhat_compactOpenFrameTest b K hk hu ψ) ?_
  intro x
  simpa only [frameBoxTest, compactOpenFrameTest, indicator, mem_preimage, K, ψ,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply] using hφ (U x.1, V x.2)

variable [IsSimpleRing B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (ha : IsUnit (a : B))
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P

include ha in
theorem quadraticPhaseSeries_of_box (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hFc : Continuous (F f)) (hF : IsFrameBoxDominated (F f)) :
    quadraticPhaseSeries (frameHaar b) (adelicFramePhase σ a) (F f) =
      quadraticPhaseSeries (frameHaar b) (adelicFramePhase σ a) f :=
  quadraticPhaseSeries_frameHaar b σ a ha f (isFrameRowTest_of_box b f hc hf)
    (isFrameRowTest_of_box b _ hFc hF)

include ha in
/-- The Poisson identity on an isometric translate of a test with box bounds. -/
theorem hasSum_framePoisson_isometry (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hFc : Continuous (F f)) (hF : IsFrameBoxDominated (F f))
    (T : Z ≃ᵐ Z) (hT : MeasurePreserving T (frameHaar b) (frameHaar b))
    (hi : ∀ x y, P (T x) (T y) = P x y) (U : X ≃L[ℝ] X) (V : Xf ≃ₜ Xf)
    (he : ∀ x, T x = (U x.1, V x.2)) :
    HasSum (fun γ : frameLattice B => F (f ∘ T) γ) (∑' γ : frameLattice B, f (T γ)) := by
  have hr (g : Z → ℂ) (hg : Continuous g) (hg' : IsFrameBoxDominated g) :
      IsFrameRowTest b (g ∘ T) := by
    rw [show g ∘ T = fun x => g (U x.1, V x.2) by funext x; rw [Function.comp_apply, he]]
    exact isFrameRowTest_of_box_comp b g hg hg' U V
  refine hasSum_framePoisson_of_rowTests b σ a ha (f ∘ T) (hr f hc hf) ?_
  rw [show F (f ∘ T) = F f ∘ T from funext (phaseFourier_comp_isometry (frameHaar b) P T hT hi f)]
  exact (hr _ hFc hF).2.2

end Langlands.Global.WeilSiegel
