import Langlands.BaseChange.TwistedCharacter.EmbeddedTestPushforward
import Langlands.HarmonicAnalysis.Distribution.OpenChartPushforward
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Lifting a test pushforward through measure-compatible charts -/

noncomputable section

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open Function MeasureTheory Set _root_.Topology
open Hecke.TestFunction (isCompact_support)

section LocalSource

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem integrable_mul_comp {p : X → Y} (hp : Continuous p)
    (f : SchwartzBruhat X) (g : SchwartzBruhat Y) :
    Integrable (fun x => f x * g (p x)) μ :=
  (f.continuous.mul (g.continuous.comp hp)).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
  [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- Local representability on clopen source charts gives a linear test pushforward. -/
theorem exists_testPushforward_of_locally_on_source {p : X → Y} (hp : Continuous p)
    (hlocal : ∀ x, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
      ∀ f : SchwartzBruhat X, support (f : X → ℂ) ⊆ U →
        ∃ k : SchwartzBruhat Y, ∀ g : SchwartzBruhat Y,
          (∫ y, k y * g y ∂ν) = ∫ z, f z * g (p z) ∂μ) :
    ∃ P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y, IsTestPushforward μ ν p P := by
  classical
  let graph : Submodule ℂ (SchwartzBruhat X × SchwartzBruhat Y) :=
    { carrier := {a | ∀ g : SchwartzBruhat Y,
        (∫ y, a.2 y * g y ∂ν) = ∫ z, a.1 z * g (p z) ∂μ}
      zero_mem' := by intro g; simp
      add_mem' := by
        intro a b ha hb g
        change (∫ y, (a.2 y + b.2 y) * g y ∂ν) =
          ∫ z, (a.1 z + b.1 z) * g (p z) ∂μ
        simp only [add_mul]
        have haν : Integrable (fun y => a.2 y * g y) ν :=
          integrable_mul_comp continuous_id a.2 g
        have hbν : Integrable (fun y => b.2 y * g y) ν :=
          integrable_mul_comp continuous_id b.2 g
        rw [integral_add haν hbν,
          integral_add (integrable_mul_comp hp a.1 g) (integrable_mul_comp hp b.1 g),
          ha g, hb g]
      smul_mem' := by
        intro c a ha g
        change (∫ y, (c * a.2 y) * g y ∂ν) = ∫ z, (c * a.1 z) * g (p z) ∂μ
        simp only [mul_assoc, integral_const_mul]
        rw [ha g] }
  let pr : graph →ₗ[ℂ] SchwartzBruhat X := (LinearMap.fst ℂ _ _).comp graph.subtype
  choose U hU hxU hlocal using hlocal
  have hsurj : Surjective pr := by
    intro f
    obtain ⟨s, hs⟩ := (isCompact_support f).elim_finite_subcover U
      (fun x => (hU x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
    have hc (t : Finset X) : IsClopen (⋃ x ∈ t, U x) :=
      isClopen_biUnion_finset (fun x _ => hU x)
    have hmem (t : Finset X) : cutoff (hc t) f ∈ pr.range := by
      induction t using Finset.induction_on with
      | empty =>
        have hf : cutoff (hc ∅) f = 0 := by ext x; simp
        rw [hf]
        exact pr.range.zero_mem
      | @insert x t hxt ih =>
        have hd := (hU x).diff (hc t)
        let b := cutoff hd f
        have hb : support (b : X → ℂ) ⊆ U x :=
          fun _ hy => (mem_of_cutoff_ne_zero hd f hy).1
        obtain ⟨k, hk⟩ := hlocal x b hb
        have he : cutoff (hc (insert x t)) f = cutoff (hc t) f + b := by
          ext y
          by_cases hyt : y ∈ ⋃ z ∈ t, U z <;> by_cases hyx : y ∈ U x <;>
            simp [b, hyt, hyx]
        rw [he]
        exact pr.range.add_mem ih ⟨⟨(b, k), hk⟩, rfl⟩
    have hf : cutoff (hc s) f = f := cutoff_eq_self (hc s) f (fun _ hx => hs hx)
    rw [← hf]
    exact hmem s
  have hinj : Injective pr := by
    intro a b hab
    have hab' : a.val.1 = b.val.1 := hab
    have hden : Distribution.density ν ⟨a.val.2, a.val.2.locallyConstant⟩ =
        Distribution.density ν ⟨b.val.2, b.val.2.locallyConstant⟩ := by
      ext g
      refine (a.property g).trans ?_
      rw [hab']
      exact (b.property g).symm
    have hsecond : a.val.2 = b.val.2 :=
      Hecke.TestFunction.ext fun y => congrArg (fun k : LocallyConstant Y ℂ => k y)
        (Distribution.RenardHaar.density_injective ν hden)
    exact Subtype.ext (Prod.ext hab' hsecond)
  let e := LinearEquiv.ofBijective pr ⟨hinj, hsurj⟩
  refine ⟨(LinearMap.snd ℂ _ _).comp (graph.subtype.comp e.symm.toLinearMap), fun f g => ?_⟩
  have he : (e.symm f).val.1 = f := e.apply_symm_apply f
  have hf := (e.symm f).property g
  change (∫ y, (e.symm f).val.2 y * g y ∂ν) = ∫ z, (e.symm f).val.1 z * g (p z) ∂μ at hf
  rw [he] at hf
  exact hf

end LocalSource

section ChartTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

private theorem integral_extension_mul {j : X → Y} (hj : IsOpenEmbedding j)
    (ν : Measure Y) (f : SchwartzBruhat X) (q : Y → ℂ) :
    (∫ y, BaseChange.openEmbeddingTestExtension hj f y * q y ∂ν) =
      ∫ x, f x * q (j x) ∂(ν.comap j) := by
  have he := hj.measurableEmbedding
  calc
    _ = ∫ y in range j, BaseChange.openEmbeddingTestExtension hj f y * q y ∂ν := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [BaseChange.openEmbeddingTestExtension_apply_of_not_mem hj f hy, zero_mul]
    _ = _ := by
      rw [← he.map_comap, he.integral_map]
      simp only [BaseChange.openEmbeddingTestExtension_apply]

variable {X₀ Y₀ : Type*} [TopologicalSpace X₀] [TopologicalSpace Y₀]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [T2Space X₀]
  [T2Space Y₀] [LocallyCompactSpace Y₀] [TotallyDisconnectedSpace Y₀]
  [MeasurableSpace X₀] [BorelSpace X₀] [MeasurableSpace Y₀] [BorelSpace Y₀]
  {μ : Measure X} {ν : Measure Y} {μ₀ : Measure X₀} {ν₀ : Measure Y₀}
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts ν₀] [ν₀.IsOpenPosMeasure]

/-- A pushforward below measure-compatible source and target charts gives one
for their lift. The target charts are clopen. -/
theorem IsTestPushforward.exists_lift {p₀ : X₀ → Y₀}
    {P₀ : SchwartzBruhat X₀ →ₗ[ℂ] SchwartzBruhat Y₀} (hP : IsTestPushforward μ₀ ν₀ p₀ P₀)
    {p : X → Y} (hp : Continuous p) {q : X → X₀} {r : Y → Y₀}
    (hcomm : ∀ x, r (p x) = p₀ (q x))
    (hX : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      IsOpenEmbedding (q ∘ (Subtype.val : U → X)) ∧
      μ₀.comap (q ∘ (Subtype.val : U → X)) = μ.comap (Subtype.val : U → X))
    (hY : ∀ y, ∃ V : Set Y, IsClopen V ∧ y ∈ V ∧
      IsOpenEmbedding (r ∘ (Subtype.val : V → Y)) ∧
      ν₀.comap (r ∘ (Subtype.val : V → Y)) = ν.comap (Subtype.val : V → Y)) :
    ∃ P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y, IsTestPushforward μ ν p P := by
  apply exists_testPushforward_of_locally_on_source hp
  intro x
  obtain ⟨U, hU, hxU, hqU, hμU⟩ := hX x
  obtain ⟨V, hV, hxV, hrV, hνV⟩ := hY (p x)
  obtain ⟨C, _, hC, hxC, hCUV⟩ := Langlands.HarmonicAnalysis.exists_compact_clopen
    ((hU.inter (hV.isOpen.preimage hp)).mem_nhds ⟨hxU, hxV⟩)
  let i : C → U := inclusion (hCUV.trans inter_subset_left)
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.inclusion _ (hC.isOpen.preimage continuous_subtype_val)
  let e : C → X₀ := q ∘ Subtype.val
  have he : IsOpenEmbedding e := hqU.comp hi
  have hμC : μ₀.comap e = μ.comap (Subtype.val : C → X) := by
    have hmi := hi.measurableEmbedding
    have hmq := hqU.measurableEmbedding
    have hmU := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
    rw [show e = (q ∘ (Subtype.val : U → X)) ∘ i from rfl,
      ← Measure.comap_comap (fun _ hs => hmi.measurableSet_image.mpr hs) hmq.injective
        (fun _ hs => hmq.measurableSet_image.mpr hs),
      hμU, Measure.comap_comap (fun _ hs => hmi.measurableSet_image.mpr hs) hmU.injective
        (fun _ hs => hmU.measurableSet_image.mpr hs)]
    rfl
  let pC : C → V := fun z => ⟨p z, (hCUV z.property).2⟩
  let j : V → Y₀ := r ∘ Subtype.val
  have hpC : Continuous pC := (hp.comp continuous_subtype_val).subtype_mk _
  have hPC : IsTestPushforward (μ.comap (Subtype.val : C → X)) ν₀ (j ∘ pC)
      (P₀.comp (BaseChange.openEmbeddingTestExtension he)) := by
    intro f g
    change (∫ y, P₀ (BaseChange.openEmbeddingTestExtension he f) y * g y ∂ν₀) =
      ∫ z, f z * g (r (p z)) ∂(μ.comap (Subtype.val : C → X))
    rw [hP, integral_extension_mul he, hμC]
    simp only [hcomm, e, comp_apply]
  obtain ⟨P, hPV⟩ := hPC.exists_openTarget hrV hpC
  change IsTestPushforward (μ.comap (Subtype.val : C → X)) (ν₀.comap j) pC P at hPV
  rw [show ν₀.comap j = ν.comap (Subtype.val : V → Y) from hνV] at hPV
  refine ⟨C, hC, hxC, fun f hf => ⟨BaseChange.openEmbeddingTestExtension
    hV.isOpen.isOpenEmbedding_subtypeVal (P (restrictClosed hC.isClosed f)), fun g => ?_⟩⟩
  rw [integral_extension_mul]
  change (∫ y : V, P (restrictClosed hC.isClosed f) y * restrictClosed hV.isClosed g y
      ∂(ν.comap (Subtype.val : V → Y))) = _
  rw [hPV]
  have hme := hC.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  calc
    _ = ∫ z, (f z * g (p z)) ∂(Measure.map (Subtype.val : C → X)
        (μ.comap (Subtype.val : C → X))) := by rw [hme.integral_map]; rfl
    _ = ∫ z in C, f z * g (p z) ∂μ := by rw [hme.map_comap, Subtype.range_coe]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have hzero : f z = 0 := notMem_support.mp (fun h => hz (hf h))
      rw [hzero, zero_mul]

end ChartTransport

end Langlands.HarmonicAnalysis.SchwartzBruhat
