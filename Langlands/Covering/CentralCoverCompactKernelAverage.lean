import Langlands.Covering.CentralCoverRightConvolutionDifferentiation
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicCompactKernelAverage

/-! # Compact averaging of test kernels on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (measure : Measure B) [IsFiniteMeasure measure]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "μ" => coverHaarMeasure hπ

/-- Compact average of the left translates of a kernel on the covering. -/
def coverLeftCompactKernelAverage (a : C(B, ℂ)) (h : E → ℂ) (x : E) : ℂ :=
  ∫ k : B, a k * h ((k : E)⁻¹ * x) ∂measure

/-- Compact average of the right translates of a kernel on the covering. -/
def coverRightCompactKernelAverage (a : C(B, ℂ)) (h : E → ℂ) (x : E) : ℂ :=
  ∫ k : B, a k * h (x * k) ∂measure

private theorem exists_finiteLevel_conjugates_le {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L) :
    ∃ L' : Subgroup E, IsFiniteLevelSubgroup π L' ∧
      ∀ k : B, ∀ l ∈ L', (k : E)⁻¹ * l * k ∈ L := by
  let L' := ⨅ k : B, L.comap (MulAut.conj (k : E)⁻¹).toMonoidHom
  have hmem (l : E) : l ∈ L' ↔ ∀ k : B, (k : E)⁻¹ * l * k ∈ L := by
    simp only [L', Subgroup.mem_iInf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, mul_assoc]
  obtain ⟨W, hW, hWL⟩ := hL.2
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.mp hW
  let conjugate (x : B × E) := (x.1 : E)⁻¹ * x.2 * x.1
  have hconj : Continuous conjugate :=
    ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)
  have hprod : (univ : Set B) ×ˢ ({1} : Set E) ⊆ conjugate ⁻¹' U := by
    rintro ⟨k, l⟩ ⟨-, hl⟩
    have h : l = 1 := hl
    simpa only [mem_preimage, conjugate, h, mul_one, inv_mul_cancel] using hU1
  obtain ⟨V, O, _, hOo, hV, hO, hVO⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hUo.preimage hconj) hprod
  refine ⟨L', ⟨?_, O, hOo.mem_nhds (hO (mem_singleton 1)), ?_⟩, ?_⟩
  · intro l hl
    exact hL.1 l (by simpa only [Subgroup.coe_one, inv_one, one_mul, mul_one] using (hmem l).1 hl 1)
  · intro l hl hlinf
    refine (hmem l).2 fun k => ?_
    have hCob : conjugate (k, l) ∈ U := hVO (show (k, l) ∈ V ×ˢ O from ⟨hV (mem_univ k), hl⟩)
    refine hWL _ (hUW hCob) ?_
    simp only [map_mul, map_inv, hlinf, mul_one, inv_mul_cancel]
  · exact fun k l hl => (hmem l).1 hl k

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

include hπ hsmooth hcalc in
theorem isCoverTestFunction_coverLeftCompactKernelAverage (a : C(B, ℂ)) {h : E → ℂ}
    (hh : IsCoverTestFunction π h) :
    IsCoverTestFunction π (coverLeftCompactKernelAverage B measure a h) := by
  let := hπ.secondCountableTopology
  let := hπ.locallyCompactSpace
  obtain ⟨Lright, hR, hright⟩ := hh.1.2.2
  obtain ⟨Lleft, hL, hleft⟩ := hh.2.2
  obtain ⟨L', hL', hconj⟩ := exists_finiteLevel_conjugates_le (π := π) B hL
  refine ⟨⟨?_, ?_, Lright, hR, ?_⟩, ?_, L', hL', ?_⟩
  · have hcont : Continuous (fun x : E × B => a x.2 * h ((x.2 : E)⁻¹ * x.1)) :=
      (a.continuous.comp continuous_snd).mul
        (hh.1.1.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
    change Continuous (fun x : E => ∫ k : B, a k * h ((k : E)⁻¹ * x) ∂measure)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous hcont (s := univ) isCompact_univ
  · intro x
    have hcont : Continuous (fun k : B => (k : E)⁻¹ * x) := continuous_subtype_val.inv.mul continuous_const
    have hint : Integrable a measure := a.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    obtain ⟨g, hg, -⟩ := integratedCoverSlice hπ hcalc measure (fun k : B => (k : E)⁻¹ * x)
      hcont a hint hh.1
    refine ⟨g, IsArchimedeanSlice.of_eventually_apply_infinite ?_⟩
    exact hg.mono fun y hy => by simpa only [coverLeftCompactKernelAverage, mul_assoc] using hy
  · intro k hk x
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      change a s * h ((s : E)⁻¹ * (x * k)) = a s * h ((s : E)⁻¹ * x)
      rw [← mul_assoc, hright k hk]
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_range (continuous_subtype_val : Continuous (Subtype.val : B → E))).mul
        hh.2.1.isCompact) ?_
    intro x hx
    by_contra hn
    apply hx
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun k => by
      have hnot : (k : E)⁻¹ * x ∉ tsupport h := fun hm =>
        hn ⟨k.val, ⟨k, rfl⟩, _, hm, mul_inv_cancel_left _ _⟩
      change a k * h ((k : E)⁻¹ * x) = 0
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  · intro l hl x
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by
      have heq : (k : E)⁻¹ * (l * x) = ((k : E)⁻¹ * l * k) * ((k : E)⁻¹ * x) := by group
      change a k * h ((k : E)⁻¹ * (l * x)) = a k * h ((k : E)⁻¹ * x)
      rw [heq, hleft _ (hconj k l hl)]

include hπ hsmooth hcalc in
theorem isCoverTestFunction_coverRightCompactKernelAverage (a : C(B, ℂ)) {h : E → ℂ}
    (hh : IsCoverTestFunction π h) :
    IsCoverTestFunction π (coverRightCompactKernelAverage B measure a h) := by
  have heq : coverRightCompactKernelAverage B measure a h =
      fun x => coverLeftCompactKernelAverage B measure a (fun y => h y⁻¹) x⁻¹ := by
    funext x
    simp only [coverRightCompactKernelAverage, coverLeftCompactKernelAverage, mul_inv_rev, inv_inv]
  rw [heq]
  exact coverTestFunction_inv hsmooth hπ (isCoverTestFunction_coverLeftCompactKernelAverage
    hπ B measure hsmooth hcalc a (coverTestFunction_inv hsmooth hπ hh))

/-- Left averaging the kernel averages the covering convolution on the output side. -/
theorem coverRightConvolution_leftCompactKernelAverage (a : C(B, ℂ)) {h f : E → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hf : Continuous f) (x : E) :
    coverRightConvolution hπ (coverLeftCompactKernelAverage B measure a h) f x =
      ∫ k : B, a k * coverRightConvolution hπ h f (x * k) ∂measure := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let integrand (g : E) (k : B) := (a k * h ((k : E)⁻¹ * g)) * f (x * g)
  have hj : Continuous (Subtype.val : B → E) := continuous_subtype_val
  have hC : Continuous (Function.uncurry integrand) :=
    ((a.continuous.comp continuous_snd).mul
      (hh.comp ((hj.comp continuous_snd).inv.mul continuous_fst))).mul
      (hf.comp (continuous_const.mul continuous_fst))
  have hS : HasCompactSupport (Function.uncurry integrand) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((isCompact_range hj).mul hc.isCompact).prod isCompact_univ) ?_
    rintro ⟨z, k⟩ hz
    have hn : (a k * h ((k : E)⁻¹ * z)) * f (x * z) ≠ 0 := hz
    have hm := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    exact ⟨⟨k.val, ⟨k, rfl⟩, _, subset_tsupport _ hm, mul_inv_cancel_left _ _⟩, mem_univ _⟩
  calc
    _ = ∫ g, (∫ k, integrand g k ∂measure) ∂μ := by
      simp only [coverRightConvolution, coverLeftCompactKernelAverage, integrand, integral_mul_const]
    _ = ∫ k, (∫ g, integrand g k ∂μ) ∂measure :=
      integral_integral_swap_of_hasCompactSupport hC hS
    _ = _ := by
      unfold coverRightConvolution
      congr 1 with k
      rw [← integral_mul_left_eq_self («μ» := μ) (fun g => integrand g k) (k : E)]
      simp only [integrand, inv_mul_cancel_left, mul_assoc, integral_const_mul]

/-- Right averaging the kernel averages the input by inverse compact translates. -/
theorem coverRightConvolution_rightCompactKernelAverage (a : C(B, ℂ)) {h f : E → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hf : Continuous f) (x : E) :
    coverRightConvolution hπ (coverRightCompactKernelAverage B measure a h) f x =
      coverRightConvolution hπ h (fun y => ∫ k : B, a k * f (y * (k : E)⁻¹) ∂measure) x := by
  let := hπ.t2Space
  let := hπ.secondCountableTopology
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let integrand (g : E) (k : B) := (a k * h (g * k)) * f (x * g)
  let shifted (g : E) (k : B) := h g * (a k * f (x * g * (k : E)⁻¹))
  have hj : Continuous (Subtype.val : B → E) := continuous_subtype_val
  have hC : Continuous (Function.uncurry integrand) :=
    ((a.continuous.comp continuous_snd).mul (hh.comp (continuous_fst.mul (hj.comp continuous_snd)))).mul
      (hf.comp (continuous_const.mul continuous_fst))
  have hS : HasCompactSupport (Function.uncurry integrand) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hc.isCompact.mul (isCompact_range hj)).prod isCompact_univ) ?_
    rintro ⟨z, k⟩ hz
    have hn : (a k * h (z * k)) * f (x * z) ≠ 0 := hz
    have hm := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    exact ⟨⟨_, subset_tsupport _ hm, (k : E)⁻¹, ⟨k⁻¹, rfl⟩, mul_inv_cancel_right _ _⟩, mem_univ _⟩
  have hC' : Continuous (Function.uncurry shifted) :=
    (hh.comp continuous_fst).mul ((a.continuous.comp continuous_snd).mul
      (hf.comp ((continuous_const.mul continuous_fst).mul (hj.comp continuous_snd).inv)))
  have hS' : HasCompactSupport (Function.uncurry shifted) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.prod isCompact_univ) ?_
    rintro ⟨z, k⟩ hz
    have hn : h z * (a k * f (x * z * (k : E)⁻¹)) ≠ 0 := hz
    exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hn).1, mem_univ _⟩
  have hchange (k : B) : (∫ g, integrand g k ∂μ) = ∫ g, shifted g k ∂μ := by
    let e := Homeomorph.mulRight (k : E)⁻¹
    have he : MeasurePreserving e μ μ := by
      refine ⟨e.continuous.measurable, ?_⟩
      exact Langlands.CompactFactorization.map_mul_right_eq_self_of_mem μ B
        (isCompact_iff_compactSpace.mpr inferInstance) (B.inv_mem k.property)
    rw [← he.integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change (a k * h (g * (k : E)⁻¹ * k)) * f (x * (g * (k : E)⁻¹)) = shifted g k
      rw [inv_mul_cancel_right, ← mul_assoc, mul_comm (a k) (h g), mul_assoc]
  calc
    _ = ∫ g, (∫ k, integrand g k ∂measure) ∂μ := by
      simp only [coverRightConvolution, coverRightCompactKernelAverage, integrand, integral_mul_const]
    _ = ∫ k, (∫ g, integrand g k ∂μ) ∂measure :=
      integral_integral_swap_of_hasCompactSupport hC hS
    _ = ∫ k, (∫ g, shifted g k ∂μ) ∂measure := by simp only [hchange]
    _ = ∫ g, (∫ k, shifted g k ∂measure) ∂μ :=
      (integral_integral_swap_of_hasCompactSupport hC' hS').symm
    _ = _ := by simp only [coverRightConvolution, shifted, integral_const_mul]

/-- Left and right compact averages preserve the covering test functions. -/
def CoverCompactKernelAverageStatement
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B] (measure : Measure B)
    [IsFiniteMeasure measure] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) : Prop :=
  have := hπ
  have := hsmooth
  have := hcalc
  have := ‹CompactSpace B›
  have := ‹BorelSpace B›
  have := ‹IsFiniteMeasure measure›
  ∀ (a : C(B, ℂ)) (h : E → ℂ), IsCoverTestFunction π h →
    IsCoverTestFunction π (coverLeftCompactKernelAverage B measure a h) ∧
    IsCoverTestFunction π (coverRightCompactKernelAverage B measure a h)

theorem coverCompactKernelAverage : CoverCompactKernelAverageStatement hπ B measure hsmooth hcalc :=
  fun a _h hh => ⟨isCoverTestFunction_coverLeftCompactKernelAverage hπ B measure hsmooth hcalc a hh,
    isCoverTestFunction_coverRightCompactKernelAverage hπ B measure hsmooth hcalc a hh⟩

private theorem finiteDimensional_span_continuousMap {X Y : Type*} [TopologicalSpace Y]
    (f : X → C(Y, ℂ))
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (range fun x => (f x : Y → ℂ)))) :
    FiniteDimensional ℂ (Submodule.span ℂ (range f)) := by
  let L : C(Y, ℂ) →ₗ[ℂ] (Y → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  let e := Submodule.equivMapOfInjective L ContinuousMap.coe_injective
    (Submodule.span ℂ (range f))
  have he : (Submodule.span ℂ (range f)).map L = Submodule.span ℂ (range fun x => (f x : Y → ℂ)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let : FiniteDimensional ℂ ((Submodule.span ℂ (range f)).map L) := he.symm ▸ hf
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

private def leftCompactKernelAverageLinearWeight (h : C(E, ℂ)) : C(B, ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun a := coverLeftCompactKernelAverage B measure a h
  map_add' a b := by
    funext x
    change (∫ k : B, (a k + b k) * h ((k : E)⁻¹ * x) ∂measure) = _
    simp only [add_mul, Pi.add_apply, coverLeftCompactKernelAverage]
    have hc : Continuous (fun k : B => h ((k : E)⁻¹ * x)) :=
      h.continuous.comp (continuous_subtype_val.inv.mul continuous_const)
    exact integral_add ((a.continuous.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((b.continuous.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' c a := by
    funext x
    change (∫ k : B, (c * a k) * h ((k : E)⁻¹ * x) ∂measure) =
      c * ∫ k : B, a k * h ((k : E)⁻¹ * x) ∂measure
    simp only [mul_assoc, integral_const_mul]

private def leftCompactKernelAverageLinearKernel (a : C(B, ℂ)) : C(E, ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun h := coverLeftCompactKernelAverage B measure a h
  map_add' h k := by
    funext x
    change (∫ b : B, a b * (h ((b : E)⁻¹ * x) + k ((b : E)⁻¹ * x)) ∂measure) = _
    simp only [mul_add, Pi.add_apply, coverLeftCompactKernelAverage]
    have hc : Continuous (fun b : B => (b : E)⁻¹ * x) := continuous_subtype_val.inv.mul continuous_const
    exact integral_add ((a.continuous.mul (h.continuous.comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((a.continuous.mul (k.continuous.comp hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c h := by
    funext x
    change (∫ k : B, a k * (c * h ((k : E)⁻¹ * x)) ∂measure) =
      c * ∫ k : B, a k * h ((k : E)⁻¹ * x) ∂measure
    simp only [mul_left_comm (a _) c, integral_const_mul]

namespace InfiniteCompact

variable (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  [CompactSpace (infiniteSubgroupPreimage π Kinf)]
  [MeasurableSpace (infiniteSubgroupPreimage π Kinf)] [BorelSpace (infiniteSubgroupPreimage π Kinf)]
  (measureK : Measure (infiniteSubgroupPreimage π Kinf)) [IsFiniteMeasure measureK]

local notation "K̃" => infiniteSubgroupPreimage π Kinf

/-- Left compact averaging preserves right compact-type finiteness of the kernel. -/
theorem isInfiniteSubgroupFinite_coverLeftCompactKernelAverage (a : C(K̃, ℂ)) (h : C(E, ℂ))
    (hh : IsInfiniteSubgroupFinite π Kinf h) :
    IsInfiniteSubgroupFinite π Kinf (coverLeftCompactKernelAverage K̃ measureK a h) := by
  let f (k : K̃) : C(E, ℂ) := ⟨fun x => h (x * k),
    h.continuous.comp (continuous_id.mul continuous_const)⟩
  let T := Submodule.span ℂ (range f)
  let : FiniteDimensional ℂ T := finiteDimensional_span_continuousMap f hh
  let L := leftCompactKernelAverageLinearKernel K̃ measureK a
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ T.map L)
  rintro _ ⟨k, rfl⟩
  refine ⟨f k, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext x
  simp only [L, leftCompactKernelAverageLinearKernel, LinearMap.coe_mk, AddHom.coe_mk,
    coverLeftCompactKernelAverage, f, ContinuousMap.coe_mk, mul_assoc]

/-- A compact weight with finite left translate span imposes left compact-type finiteness
on the averaged kernel. -/
theorem isInfiniteSubgroupFinite_coverLeftCompactKernelAverage_inv [measureK.IsMulLeftInvariant]
    (a : C(K̃, ℂ)) (h : C(E, ℂ))
    (ha : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K̃ => fun t => a (k⁻¹ * t)))) :
    IsInfiniteSubgroupFinite π Kinf (fun x => coverLeftCompactKernelAverage K̃ measureK a h x⁻¹) := by
  let f (k : K̃) : C(K̃, ℂ) := ⟨fun t => a (k⁻¹ * t),
    a.continuous.comp (continuous_const.mul continuous_id)⟩
  let T := Submodule.span ℂ (range f)
  let : FiniteDimensional ℂ T := finiteDimensional_span_continuousMap f ha
  let L := (LinearMap.funLeft ℂ ℂ (fun x : E => x⁻¹)).comp (leftCompactKernelAverageLinearWeight K̃ measureK h)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ T.map L)
  rintro _ ⟨k, rfl⟩
  refine ⟨f k, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext x
  change (∫ t : K̃, a (k⁻¹ * t) * h ((t : E)⁻¹ * x⁻¹) ∂measureK) =
    ∫ t : K̃, a t * h ((t : E)⁻¹ * (x * k)⁻¹) ∂measureK
  rw [← integral_mul_left_eq_self (fun t : K̃ => a (k⁻¹ * t) * h ((t : E)⁻¹ * x⁻¹)) k]
  simp only [inv_mul_cancel_left, Subgroup.coe_mul, mul_inv_rev, mul_assoc]

/-- A compact weight with finite left translate span imposes right compact-type finiteness
on the right averaged kernel. -/
theorem isInfiniteSubgroupFinite_coverRightCompactKernelAverage [measureK.IsMulLeftInvariant]
    (a : C(K̃, ℂ)) (h : C(E, ℂ))
    (ha : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : K̃ => fun t => a (k⁻¹ * t)))) :
    IsInfiniteSubgroupFinite π Kinf (coverRightCompactKernelAverage K̃ measureK a h) := by
  have heq : coverRightCompactKernelAverage K̃ measureK a h =
      fun x => coverLeftCompactKernelAverage K̃ measureK a (fun y => h y⁻¹) x⁻¹ := by
    funext x
    simp only [coverRightCompactKernelAverage, coverLeftCompactKernelAverage, mul_inv_rev, inv_inv]
  rw [heq]
  exact isInfiniteSubgroupFinite_coverLeftCompactKernelAverage_inv Kinf measureK a
    ⟨fun x => h x⁻¹, h.continuous.comp continuous_inv⟩ ha

end InfiniteCompact

end Langlands.Covering.CentralCover
