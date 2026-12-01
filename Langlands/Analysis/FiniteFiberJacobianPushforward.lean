import Langlands.Analysis.CountableBranchPushforward
import Langlands.Analysis.NonarchimedeanChangeOfVariables
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Haar domination from inverse Jacobians and finite fibers -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Langlands.Analysis

universe u v

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type v} [Fintype ι] [DecidableEq ι]

local notation "E" => (ι → F)

private theorem map_le_of_open_branches {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace X] [OpensMeasurableSpace X] [LindelofSpace X]
    {p : X → Y} (hp : Measurable p) (μ : Measure X) (ν : Measure Y) (c : ℝ≥0∞) (b : ℕ)
    (hlocal : ∀ x : X, ∃ s : Set X, x ∈ s ∧ IsOpen s ∧
      MeasurableEmbedding (fun z : s => p z.val) ∧
      (μ.restrict s).map p ≤ c • ν.restrict (p '' s))
    (hfiber : ∀ y, ENat.card {x // p x = y} ≤ (b : ℕ∞)) :
    μ.map p ≤ (c * (b : ℝ≥0∞)) • ν := by
  classical
  choose s hmem hopen hbranch hmap using hlocal
  have hcover : univ ⊆ ⋃ x, s x := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨r, hr, hsub⟩ := isLindelof_univ.elim_countable_subcover s hopen hcover
  rcases r.eq_empty_or_nonempty with rfl | hrne
  · have hX : IsEmpty X := ⟨fun x => by simpa using hsub (mem_univ x)⟩
    rw [Measure.eq_zero_of_isEmpty μ, Measure.map_zero]
    exact bot_le
  obtain ⟨a, ha⟩ := hr.exists_eq_range hrne
  have hall : ⋃ i, s (a i) = univ := by
    refine eq_univ_of_univ_subset fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
    obtain ⟨hir, hi⟩ := mem_iUnion.mp hi
    obtain ⟨j, rfl⟩ := show i ∈ range a from ha ▸ hir
    exact mem_iUnion.mpr ⟨j, hi⟩
  exact boundedBranchPushforward p μ ν (s ∘ a) c b hp hall
    (fun i => (hopen (a i)).measurableSet) (fun i => hbranch (a i))
    (fun i => hmap (a i)) hfiber

omit [IsUltrametricDist F] [DecidableEq ι] in
private theorem measurableEmbedding_restrict_ball {f : E → E} {S B : Set E}
    (hS : MeasurableSet S) (hB : IsCompact B) (hcont : ContinuousOn f B) (hinj : InjOn f B) :
    MeasurableEmbedding (fun z : (Subtype.val : S → E) ⁻¹' B => f z.val.val) := by
  let U : Set S := (Subtype.val : S → E) ⁻¹' B
  let V : Set B := (Subtype.val : B → E) ⁻¹' S
  let swap : U ≃ᵐ V :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk.subtype_mk
      measurable_invFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk.subtype_mk }
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hBemb : Topology.IsClosedEmbedding (fun z : B => f z.val) :=
    hcont.domRestrict.isClosedEmbedding (fun x y h => Subtype.ext (hinj x.property y.property h))
  exact hBemb.measurableEmbedding.comp ((MeasurableEmbedding.subtype_coe
    (measurable_subtype_coe hS : MeasurableSet V)).comp swap.measurableEmbedding)

/-- A uniform inverse-determinant bound and a uniform fiber bound on a measurable
domain give Haar domination for the pushforward from that domain. -/
theorem map_restrict_le_of_strictFDeriv_finite_fibers
    (ν : Measure F) [IsAddHaarMeasure ν] (χ : F →*₀ ℝ≥0)
    (hχ : ∀ z : F, z ≠ 0 → ν.map (fun x => z * x) = (χ z)⁻¹ • ν)
    (μ : Measure E) [IsAddHaarMeasure μ] {f : E → E} (hf : Measurable f)
    {S : Set E} (hS : MeasurableSet S) (c : ℝ≥0∞) (b : ℕ)
    (hderiv : ∀ x ∈ S, ∃ L : E ≃L[F] E,
      HasStrictFDerivAt f (L : E →L[F] E) x ∧
      (↑((χ (LinearMap.det L.toLinearEquiv.toLinearMap))⁻¹) : ℝ≥0∞) ≤ c)
    (hfiber : ∀ y, ENat.card {x : S // f x.val = y} ≤ (b : ℕ∞)) :
    (μ.restrict S).map f ≤ (c * (b : ℝ≥0∞)) • μ := by
  let fS : S → E := f ∘ Subtype.val
  let μS : Measure S := μ.comap Subtype.val
  let hsub := MeasurableEmbedding.subtype_coe hS
  have hfS : Measurable fS := hf.comp measurable_subtype_coe
  have htransport : μS.map fS = (μ.restrict S).map f := by
    rw [← Measure.map_map hf hsub.measurable, map_comap_subtype_coe hS]
  rw [← htransport]
  refine map_le_of_open_branches hfS μS μ c b (fun x => ?_) hfiber
  obtain ⟨L, hL, hbound⟩ := hderiv x.val x.property
  obtain ⟨R, hR, hmap⟩ := local_map_restrict_eq_inv_det_of_hasStrictFDerivAt ν χ hχ μ L hL
  obtain ⟨W, hW, happrox⟩ := hL.approximates_deriv_on_nhds (c := 1) (Or.inr zero_lt_one)
  obtain ⟨R', hR', hsubW⟩ := nhds_basis_closedBall.mem_iff.mp hW
  let r := min R R'
  have hr : 0 < r := lt_min hR hR'
  let B := closedBall x.val r
  let U : Set S := (Subtype.val : S → E) ⁻¹' B
  have hBU : IsOpen U := (IsUltrametricDist.isOpen_closedBall x.val hr.ne').preimage
    continuous_subtype_val
  have hcont : ContinuousOn f B :=
    (happrox.mono_set ((closedBall_subset_closedBall (min_le_right _ _)).trans hsubW)).continuousOn
  obtain ⟨hbij, hpush⟩ := hmap r ⟨hr, min_le_left _ _⟩
  have hbranch : MeasurableEmbedding (fun z : U => fS z.val) :=
    measurableEmbedding_restrict_ball hS (isCompact_closedBall _ _) hcont hbij.injOn
  refine ⟨U, mem_closedBall_self hr.le, hBU, hbranch, ?_⟩
  have hUimage : MeasurableSet (fS '' U) := by
    rw [show fS '' U = Set.range (fun z : U => fS z.val) by
      ext y
      exact ⟨fun ⟨z, hz, heq⟩ => ⟨⟨z, hz⟩, heq⟩,
        fun ⟨z, heq⟩ => ⟨z.val, z.property, heq⟩⟩]
    exact hbranch.measurableSet_range
  have hraw : (μS.restrict U).map fS ≤ (μ.restrict B).map f := by
    rw [← Measure.map_map hf hsub.measurable, ← hsub.restrict_map, map_comap_subtype_coe hS]
    exact Measure.map_mono (Measure.restrict_mono_measure Measure.restrict_le_self _) hf
  have hrestrict : ((μS.restrict U).map fS).restrict (fS '' U) = (μS.restrict U).map fS := by
    have hUsub : U ⊆ fS ⁻¹' (fS '' U) := fun x hx => mem_image_of_mem fS hx
    rw [Measure.restrict_map hfS hUimage, Measure.restrict_restrict (hfS hUimage),
      inter_eq_right.mpr hUsub]
  have hdom : (μ.restrict B).map f ≤ c • μ := by
    rw [hpush]
    refine Measure.le_iff.mpr fun s hs => ?_
    simpa only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def] using
      mul_le_mul' hbound (Measure.restrict_le_self (s := f '' B) s)
  calc
    (μS.restrict U).map fS = ((μS.restrict U).map fS).restrict (fS '' U) := hrestrict.symm
    _ ≤ (c • μ).restrict (fS '' U) := Measure.restrict_mono_measure (hraw.trans hdom) _
    _ = c • μ.restrict (fS '' U) := Measure.restrict_smul _ _ _

/-- Finite fibers and a bound for the inverse absolute determinant of the strict
Jacobian imply domination by a multiple of additive Haar measure. -/
def FiniteFiberJacobianPushforwardStatement.{w, w'} : Prop :=
  ∀ {F : Type w} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] {ι : Type w'} [Fintype ι] [DecidableEq ι]
    (ν : Measure F) [IsAddHaarMeasure ν] (χ : F →*₀ ℝ≥0),
    (∀ z : F, z ≠ 0 → ν.map (fun x => z * x) = (χ z)⁻¹ • ν) →
    ∀ (μ : Measure (ι → F)) [IsAddHaarMeasure μ] {f : (ι → F) → (ι → F)},
      Measurable f → ∀ {S : Set (ι → F)}, MeasurableSet S → ∀ (c : ℝ≥0∞) (b : ℕ),
      (∀ x ∈ S, ∃ L : (ι → F) ≃L[F] (ι → F),
        HasStrictFDerivAt f (L : (ι → F) →L[F] (ι → F)) x ∧
        (↑((χ (LinearMap.det L.toLinearEquiv.toLinearMap))⁻¹) : ℝ≥0∞) ≤ c) →
      (∀ y, ENat.card {x : S // f x.val = y} ≤ (b : ℕ∞)) →
      (μ.restrict S).map f ≤ (c * (b : ℝ≥0∞)) • μ

theorem finiteFiberJacobianPushforward : FiniteFiberJacobianPushforwardStatement.{u, v} := by
  intro F _ _ _ _ _ ι _ _ ν _ χ hχ μ _ f hf S hS c b hderiv hfiber
  exact map_restrict_le_of_strictFDeriv_finite_fibers ν χ hχ μ hf hS c b hderiv hfiber

end Langlands.Analysis
