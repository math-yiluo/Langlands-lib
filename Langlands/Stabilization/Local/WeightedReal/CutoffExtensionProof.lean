import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Langlands.Analysis.LocalSmoothCutoff

/-! # Density of compact tests and extension by one height cutoff -/

noncomputable section

open Langlands.Analysis TopologicalSpace Set Function
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

theorem testTopology_addGroup :
    @IsTopologicalAddGroup _ (testTopology E X) _ :=
  isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht

theorem testTopology_smul :
    @ContinuousSMul ℝ _ _ _ (testTopology E X) :=
  continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ => ht

theorem testTopology_locallyConvex :
    @LocallyConvexSpace ℝ _ _ _ _ _ (testTopology E X) :=
  .sInf fun _ ⟨_, _, _, ht⟩ => ht

theorem continuous_extend_chart (p : X) :
    letI := testTopology E X
    Continuous (ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) p) := by
  exact continuous_sInf_rng.mpr fun _ ht => ht.1 p

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A]
  {H : X → A} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)

/-- Smooth height multiplication is continuous on compactly supported tests. -/
theorem continuous_multiplyByCutoff [FiniteDimensional ℝ E]
    (b : ManifoldTestFunction 𝓘(ℝ, V) A) :
    letI := testTopology E X
    Continuous (multiplyByCutoff E V hH b) := by
  let := testTopology E X
  have := testTopology_addGroup E (X := X)
  have := testTopology_smul E (X := X)
  have := testTopology_locallyConvex E (X := X)
  let m := multiplyByCutoff E V hH b
  change Continuous m
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced m, continuousSMul_induced (m.restrictScalars ℝ),
    LocallyConvexSpace.induced (m.restrictScalars ℝ)⟩
  intro p
  rw [continuous_induced_rng]
  let Ω := ManifoldTestFunction.openChartTarget 𝓘(ℝ, E) p
  let i := ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) p
  change Continuous (m.comp i)
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro K hK
  let e := extChartAt 𝓘(ℝ, E) p
  let v : E → ℂ := fun y => b.val (H (e.symm y))
  have hv : ContDiffOn ℝ ∞ v (Ω : Set E) :=
    ((b.property.1.comp hH).comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  obtain ⟨a, -, ha, -, hg⟩ := exists_contDiff_cutoff_smul Ω.isOpen K.isCompact hK hv
  let B := TestFunction.bilinLeftCLM (Ω := Ω) (ContinuousLinearMap.mul ℂ ℂ) hg
  have he : m.comp i ∘ (TestFunction.ofSupportedIn hK : 𝓓_{K}(E, ℂ) → 𝓓(Ω, ℂ)) =
      i ∘ B ∘ TestFunction.ofSupportedIn hK := by
    funext g
    apply Subtype.ext
    funext x
    change b.val (H x) * (i (TestFunction.ofSupportedIn hK g)).val x =
      (i (B (TestFunction.ofSupportedIn hK g))).val x
    simp only [i, ManifoldTestFunction.ofOpenChartTest_apply]
    by_cases hx : x ∈ e.source
    · change x ∈ (extChartAt 𝓘(ℝ, E) p).source at hx
      simp only [indicator_of_mem hx, comp_apply]
      change b.val (H x) * g (e x) = g (e x) * (a (e x) • v (e x))
      by_cases hy : e x ∈ K
      · have hax : a (e x) = 1 := ha hy
        have hvx : v (e x) = b.val (H x) := by simp only [v, e.left_inv hx]
        rw [hax, one_smul, hvx, mul_comm]
      · rw [show g (e x) = 0 from g.zero_on_compl hy, mul_zero, zero_mul]
    · change x ∉ (extChartAt 𝓘(ℝ, E) p).source at hx
      simp only [indicator_of_notMem hx, mul_zero]
  rw [he]
  exact (continuous_extend_chart E p).comp (B.continuous.comp (TestFunction.continuous_ofSupportedIn hK))

/-- The inclusion is continuous because each of its cutoff coordinates is. -/
theorem continuous_includeCompactTest [FiniteDimensional ℝ E] :
    letI := testTopology E X
    letI := almostCompactTopology E V H
    Continuous (includeCompactTest E V hH) := by
  let := testTopology E X
  exact continuous_induced_rng.mpr (continuous_pi fun b => continuous_multiplyByCutoff E V hH b)

variable [FiniteDimensional ℝ V] [T2Space A] [SecondCountableTopology A] [IsManifold 𝓘(ℝ, V) ∞ A]

/-- Choose a smooth cutoff identically one on a given compact height set. -/
theorem exists_height_cutoff_on {K : Set A} (hK : IsCompact K) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, V) A, ∀ a ∈ K, b.val a = 1 := by
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace V A
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨b, hb, -, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior hK.isClosed hKL
  have hbc : HasCompactSupport b := hL.of_isClosed_subset isClosed_closure
    (closure_minimal (hs ▸ interior_subset) hL.isClosed)
  refine ⟨⟨fun y => (b y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hb, ?_⟩, ?_⟩
  · apply hbc.mono
    intro y hy h
    exact hy (by simp [show b y = 0 from h])
  · intro a ha
    change (b a : ℂ) = 1
    rw [(h1 a).mp ha, Complex.ofReal_one]

/-- At any test `f` a single compact cutoff controls a whole neighborhood:
adding any remainder left by the cutoff keeps the result in that neighborhood. -/
theorem exists_cutoff_remainder_mem (f : almostCompact E V H) :
    letI := almostCompactTopology E V H
    ∀ U ∈ 𝓝 f, ∃ b : ManifoldTestFunction 𝓘(ℝ, V) A,
      ∀ g, f + (g - includeCompactTest E V hH (cutoffFamily E V H g b)) ∈ U := by
  let := testTopology E X
  let := almostCompactTopology E V H
  intro U hU
  have hi : Topology.IsInducing (cutoffFamily E V H) := ⟨rfl⟩
  rw [hi.nhds_eq_comap, nhds_pi, Filter.mem_comap] at hU
  obtain ⟨B, hB, hsub⟩ := hU
  obtain ⟨s, W, hW, hs⟩ := Filter.mem_pi'.mp hB
  have hK : IsCompact (⋃ c ∈ s, tsupport c.val) :=
    s.isCompact_biUnion fun c _ => c.property.2
  obtain ⟨b, hb⟩ := exists_height_cutoff_on V hK
  refine ⟨b, fun g => hsub (hs ?_)⟩
  intro c hc
  have he : cutoffFamily E V H (includeCompactTest E V hH (cutoffFamily E V H g b)) c =
      cutoffFamily E V H g c := by
    apply Subtype.ext
    funext x
    change c.val (H x) * (b.val (H x) * g.val x) = c.val (H x) * g.val x
    by_cases hx : H x ∈ tsupport c.val
    · rw [hb _ (mem_iUnion₂.mpr ⟨c, hc, hx⟩), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, he, sub_self, add_zero]
  exact mem_of_mem_nhds (hW c)

/-- Compact tests can reproduce the prescribed coordinates at any finite family of cutoffs. -/
theorem denseRange_includeCompactTest :
    letI := almostCompactTopology E V H
    DenseRange (includeCompactTest E V hH) := by
  let := almostCompactTopology E V H
  intro f
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨b, hb⟩ := exists_cutoff_remainder_mem E V hH f U hU
  exact ⟨_, by simpa only [map_neg, Pi.neg_apply, sub_neg_eq_add, ← add_assoc, add_neg_cancel,
    zero_add] using hb (-f), ⟨cutoffFamily E V H f b, rfl⟩⟩

/-- Restriction to one coordinate suffices for any continuous form. -/
theorem exists_cutoff_preserving_form (L : almostCompact E V H →ₗ[ℂ] ℂ)
    (hL : letI := almostCompactTopology E V H; Continuous L) :
    ∃ b : ManifoldTestFunction 𝓘(ℝ, V) A,
      ∀ g, L (includeCompactTest E V hH (cutoffFamily E V H g b)) = L g := by
  let := almostCompactTopology E V H
  have hu : L ⁻¹' {1}ᶜ ∈ 𝓝 (0 : almostCompact E V H) :=
    (isClosed_singleton.isOpen_compl.preimage hL).mem_nhds (by simp)
  obtain ⟨b, hb⟩ := exists_cutoff_remainder_mem E V hH 0 _ hu
  refine ⟨b, fun g => ?_⟩
  let d := L g - L (includeCompactTest E V hH (cutoffFamily E V H g b))
  by_contra hn
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  apply hb (d⁻¹ • g)
  change L (0 + (d⁻¹ • g - includeCompactTest E V hH (cutoffFamily E V H (d⁻¹ • g) b))) = 1
  rw [zero_add, map_smul, Pi.smul_apply, map_smul, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_sub]
  exact inv_mul_cancel₀ hd

/-- The height cutoff extension criterion for continuous linear forms. -/
theorem cutoffExtension
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H) :
    CutoffExtensionStatement E X V A H hH := by
  let := testTopology E X
  let := almostCompactTopology E V H
  have hd := denseRange_includeCompactTest E V hH
  refine ⟨continuous_includeCompactTest E V hH, hd, fun ℓ hℓ => ?_⟩
  constructor
  · rintro ⟨L, ⟨hL, rfl⟩, -⟩
    obtain ⟨b, hb⟩ := exists_cutoff_preserving_form E V hH L hL
    exact ⟨b, LinearMap.ext fun f => hb (includeCompactTest E V hH f)⟩
  · rintro ⟨b, hb⟩
    let L := ℓ.comp ((LinearMap.proj b).comp (cutoffFamily E V H))
    have hT : Continuous (cutoffFamily E V H) := continuous_induced_dom
    have hL : Continuous L := hℓ.comp ((continuous_apply b).comp hT)
    refine ⟨L, ⟨hL, hb⟩, ?_⟩
    rintro L' ⟨hL', hres⟩
    exact LinearMap.ext (congrFun (hd.equalizer hL' hL
      (congrArg DFunLike.coe (hres.trans hb.symm))))

end Langlands.Stabilization.Local.WeightedReal
