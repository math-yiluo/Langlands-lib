import Langlands.Stabilization.Ordinary.Local.LocalTestNonvanishing
import Langlands.Stabilization.Ordinary.Local.LocalTestRegularityProof
import Langlands.Analysis.CompactHeightAverage
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Stabilization.Geometric.KGroupCentreHeight

/-! # Producing nonzero local values by compact averaging -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Geometry.Manifold Langlands.Analysis.CompactHeightAverage
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors MeasureTheory
open scoped Manifold ContDiff TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

namespace LocalTestNonvanishing

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ]

private def average (g : G) (w : C(K, ℂ)) (f : G → ℂ) (x : G) : ℂ :=
  ∫ k, w k * f (g * (k : G)⁻¹ * x) ∂μ

private theorem finite_average_left [μ.IsMulLeftInvariant] (g : G)
    (w : C(K, ℂ)) (hw : w ∈ finiteWeights) (f : G → ℂ)
    (hf : Continuous f) (hfin : f ∈ LocalTestData.biFinite K) :
    average μ g w f ∈ LocalTestData.biFinite K := by
  obtain ⟨W, hW, h⟩ := hfin
  let V : Submodule ℂ W :=
    { carrier := {u | Continuous u.val}
      zero_mem' := continuous_const
      add_mem' := fun ha hb => Continuous.add ha hb
      smul_mem' := fun c _ ha => continuous_const.smul ha }
  let U := orbitSpan leftRegular w
  have hU : FiniteDimensional ℂ U := hw
  let p (x : G) : V →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun v => ⟨fun k => v.val.val (g * (k : G)⁻¹ * x),
        (show Continuous v.val.val from v.property).comp
          ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have comm (a b : C(K, ℂ)) : weightCLM μ a b = weightCLM μ b a := by
    simp only [weightCLM_apply, mul_comm]
  let T : U →ₗ[ℂ] V →ₗ[ℂ] (G → ℂ) := LinearMap.mk₂ ℂ
    (fun u v x => weightCLM μ u.val (p x v))
    (by intro a b v; funext x; simp only [Submodule.coe_add, Pi.add_apply];
        rw [comm, map_add, comm (p x v) a.val, comm (p x v) b.val])
    (by intro c a v; funext x; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply];
        rw [comm, map_smul, comm (p x v)])
    (by intro a b c; funext x; simp only [map_add, Pi.add_apply])
    (by intro c a b; funext x; simp only [map_smul, Pi.smul_apply])
  refine ⟨LinearMap.range (TensorProduct.lift T), inferInstance, ?_⟩
  intro a b
  let u : U := ⟨_, action_mem_orbitSpan leftRegular a⁻¹ w⟩
  let v : V := ⟨⟨fun x => f (x * b.val), by simpa using h 1 b⟩,
    hf.comp (continuous_id.mul continuous_const)⟩
  refine ⟨u ⊗ₜ[ℂ] v, ?_⟩
  rw [TensorProduct.lift.tmul]
  funext x
  change weightCLM μ u.val (p x v) = ∫ k, w k * f (g * (k : G)⁻¹ * (a.val * x * b.val)) ∂μ
  rw [weightCLM_apply, ← integral_mul_left_eq_self (μ := μ)
    (fun k : K => w k * f (g * (k : G)⁻¹ * (a.val * x * b.val))) a]
  congr 1
  funext k
  change leftRegular a⁻¹ w k * f (g * (k : G)⁻¹ * x * b.val) = _
  simp [leftRegular_apply, mul_assoc]

private theorem smooth_average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g : G) (w : C(K, ℂ)) (f : G → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (average μ g w f) := by
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let A := {u : G → ℂ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ u}
  let step (X : GroupLieAlgebra 𝓘(ℝ, E) G) (u : A) : A :=
    ⟨_, contMDiff_groupDirectionalValue 𝓘(ℝ, E) X u.property⟩
  let Φ (u : A) (k : K) (x : G) := w k * u.val (g * (k : G)⁻¹ * x)
  have hs (u : A) (k : K) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (Φ u k) :=
    ((ContinuousLinearMap.mul ℝ ℂ (w k)).contDiff.contMDiff).comp
      (u.property.comp (contMDiff_const.mul contMDiff_id))
  have hd (u : A) (k : K) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
      groupDirectionalValue 𝓘(ℝ, E) X (Φ u k) = Φ (step X u) k := by
    funext x
    have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => u.val (g * (k : G)⁻¹ * y)) :=
      u.property.comp (contMDiff_const.mul contMDiff_id)
    exact (groupDirectionalValue_const_smul 𝓘(ℝ, E) X (w k) h x).trans
      (congrArg (fun z : ℂ => w k * z)
        (groupDirectionalValue_leftTranslation 𝓘(ℝ, E) X (g * (k : G)⁻¹) u.val x))
  have hc (u : A) : Continuous (fun p : K × G => Φ u p.1 p.2) :=
    (w.continuous.comp continuous_fst).mul (u.property.continuous.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst).inv).mul continuous_snd))
  refine (contMDiff_integral_of_dominated_invariantDerivatives (μ := μ) (f := Φ)
    step hs hd ?_ ?_).1 ⟨f, hf⟩
  · intro u x
    exact ((hc u).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro u x
    obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds x
    obtain ⟨B, hB⟩ := (isCompact_univ.prod hL).bddAbove_image (hc u).norm.continuousOn
    exact ⟨L, hx, fun _ => B, integrable_const _, fun k y hy =>
      hB ⟨(k, y), ⟨Set.mem_univ _, hy⟩, rfl⟩⟩

end Compact

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_component {w : NumberField.InfinitePlace F}
    (H : LocalTestData (.inl w)) (i : H.I) (x y : (H.C i).points) (f : H.Test)
    (hx : H.eval i x f ≠ 0) : ∃ u : H.componentTests i, u.val y ≠ 0 := by
  let G := (H.C i).points
  let K := H.K i
  let : IsTopologicalGroup G := (H.C i).isTopologicalGroup_points
  let : T2Space G := (H.C i).t2Space_points
  let : CompactSpace K := isCompact_iff_compactSpace.mp (H.compact i)
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := Measure.haar
  obtain ⟨E, _, _, _, _, hl, hs⟩ := (localTestRegularity F).2 w (H.C i)
  obtain ⟨hf, hb⟩ := (hs K (f i).val).mp (f i).property.1
  let g : G := x * y⁻¹
  let b : C(K, ℂ) := ⟨fun k => (f i).val (g * (k : G)⁻¹ * y),
    hf.continuous.comp ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const)⟩
  have hex : ∃ a : C(K, ℂ), a ∈ finiteWeights ∧ average ν g a (f i).val y ≠ 0 := by
    by_contra! h
    have he : b = 0 := by
      apply eq_of_finiteWeights ν
      intro a ha
      simpa only [ContinuousMap.zero_apply, mul_zero, integral_zero] using
        (show (∫ k, a k * b k ∂ν) = 0 from h a ha)
    apply hx
    change (f i).val x = 0
    simpa [b, g] using DFunLike.congr_fun he 1
  obtain ⟨a, ha, hy⟩ := hex
  refine ⟨⟨average ν g a (f i).val, (hs K _).mpr ⟨smooth_average ν g a _ hf,
    finite_average_left ν g a ha _ hf.continuous hb⟩, ?_, ?_⟩, hy⟩
  · intro z t
    unfold average
    rw [← integral_const_mul]
    congr 1
    funext k
    rw [← mul_assoc (g * (k : G)⁻¹), (H.central i z _).eq.symm, mul_assoc (H.embed i z),
      (f i).property.2.1, mul_left_comm]
  · obtain ⟨L, hL, h⟩ := (f i).property.2.2
    let p : K × G → G := fun q => (g * (q.1 : G)⁻¹)⁻¹ * q.2
    have hp : Continuous p :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst).inv).inv.mul continuous_snd
    refine ⟨p '' (Set.univ ×ˢ L), (isCompact_univ.prod hL).image hp, ?_⟩
    intro t ht
    have hex' : ∃ k : K, (f i).val (g * (k : G)⁻¹ * t) ≠ 0 := by
      by_contra! hz
      exact ht (by simp [average, hz])
    obtain ⟨k, hk⟩ := hex'
    obtain ⟨z, hz⟩ := h _ hk
    refine ⟨z, (k, _), ⟨Set.mem_univ _, hz⟩, ?_⟩
    change (g * (k : G)⁻¹)⁻¹ * (H.embed i z * (g * (k : G)⁻¹ * t)) = _
    rw [← mul_assoc (H.embed i z), (H.central i z _).eq,
      mul_assoc _ (H.embed i z) t, inv_mul_cancel_left]

private theorem finite_component {p : FinitePlace F} (H : LocalTestData (.inr p))
    (i : H.I) (x y : (H.C i).points) (f : H.Test) (hx : H.eval i x f ≠ 0) :
    ∃ u : H.componentTests i, u.val y ≠ 0 := by
  let := (H.C i).isTopologicalGroup_points
  let g := x * y⁻¹
  have hf : IsLocallyConstant (f i).val := (f i).property.1
  refine ⟨⟨fun t => (f i).val (g * t), hf.comp_continuous (continuous_const.mul continuous_id),
    ?_, ?_⟩, ?_⟩
  · intro z t
    dsimp only
    rw [← mul_assoc, (H.central i z g).eq.symm, mul_assoc, (f i).property.2.1]
  · obtain ⟨L, hL, h⟩ := (f i).property.2.2
    refine ⟨(fun t => g⁻¹ * t) '' L, hL.image (continuous_const.mul continuous_id), ?_⟩
    intro t ht
    obtain ⟨z, hz⟩ := h (g * t) ht
    refine ⟨z, _, hz, ?_⟩
    change g⁻¹ * (H.embed i z * (g * t)) = _
    rw [← mul_assoc (H.embed i z), (H.central i z _).eq,
      mul_assoc _ (H.embed i z) t, inv_mul_cancel_left]
  · change (f i).val (x * y⁻¹ * y) ≠ 0
    rwa [inv_mul_cancel_right]

end LocalTestNonvanishing

open LocalTestNonvanishing in
theorem localTestNonvanishing : LocalTestNonvanishingStatement := by
  classical
  intro F _ _ v H i x y f hx
  have h : ∃ u : H.componentTests i, u.val y ≠ 0 := by
    cases v with
    | inl w => exact infinite_component H i x y f hx
    | inr p => exact finite_component H i x y f hx
  obtain ⟨u, hu⟩ := h
  refine ⟨Function.update f i u, ?_⟩
  change (Function.update f i u i).val y ≠ 0
  rwa [Function.update_self]

end Langlands.Stabilization.Ordinary.Local
