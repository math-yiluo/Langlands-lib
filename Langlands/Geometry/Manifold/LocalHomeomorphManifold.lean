import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph

/-! # Manifold structures lifted along local homeomorphisms -/

set_option autoImplicit false

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace IsLocalHomeomorph

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [ChartedSpace H Y] {f : X → Y} (hf : IsLocalHomeomorph f)

private def liftedChart (x : X) : OpenPartialHomeomorph X H :=
  (hf.localInverseAt x).symm.trans (chartAt H (f x))

private theorem mem_liftedChart_source (x : X) : x ∈ (hf.liftedChart (H := H) x).source := by
  rw [liftedChart, OpenPartialHomeomorph.trans_source]
  exact ⟨hf.self_mem_localInverseAt_target, by simp only [mem_preimage, localInverseAt_symm,
    mem_chart_source]⟩

/-- Compose the local sheets with the preferred charts on the base. -/
@[instance_reducible]
def liftedChartedSpace : ChartedSpace H X where
  atlas := range hf.liftedChart
  chartAt := hf.liftedChart
  mem_chart_source := hf.mem_liftedChart_source
  chart_mem_atlas x := mem_range_self x

private theorem liftedChart_apply (x a : X) : hf.liftedChart x a = chartAt H (f x) (f a) := by
  simp only [liftedChart, OpenPartialHomeomorph.trans_apply, localInverseAt_symm]

private theorem liftedChart_transition (x y : X) :
    let e := (hf.liftedChart x).symm.trans (hf.liftedChart y)
    let b := (chartAt H (f x)).symm.trans (chartAt H (f y))
    e.source ⊆ b.source ∧ EqOn e b e.source := by
  intro e b
  have hproj (z : H) (hz : z ∈ (hf.liftedChart x).target) :
      f ((hf.liftedChart x).symm z) = (chartAt H (f x)).symm z := by
    change f (hf.localInverseAt x ((chartAt H (f x)).symm z)) = _
    apply hf.apply_localInverseAt_of_mem
    exact hz.2
  constructor
  · intro z hz
    have hz' : z ∈ (hf.liftedChart x).target ∧
        (hf.liftedChart x).symm z ∈ (hf.liftedChart y).source := hz
    refine ⟨?_, ?_⟩
    · exact hz'.1.1
    · change (chartAt H (f x)).symm z ∈ (chartAt H (f y)).source
      rw [← hproj z hz'.1]
      simpa only [liftedChart, OpenPartialHomeomorph.trans_source, mem_preimage,
        OpenPartialHomeomorph.symm_symm, localInverseAt_symm] using hz'.2.2
  · intro z hz
    have hz' : z ∈ (hf.liftedChart x).target := hz.1
    exact (hf.liftedChart_apply y _).trans (congrArg (chartAt H (f y)) (hproj z hz'))

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (I : ModelWithCorners 𝕜 V H) {n : ℕ∞ω}

/-- The chart transitions on the lift are restrictions of transitions on the base. -/
theorem isManifold_liftedChartedSpace [IsManifold I n Y] :
    let : ChartedSpace H X := hf.liftedChartedSpace
    IsManifold I n X := by
  intro
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let e := (hf.liftedChart (H := H) x).symm.trans (hf.liftedChart (H := H) y)
  let b := (chartAt H (f x)).symm.trans (chartAt H (f y))
  obtain ⟨hsub, hEq⟩ := hf.liftedChart_transition (H := H) x y
  have hb : b ∈ contDiffGroupoid n I :=
    (contDiffGroupoid n I).compatible (chart_mem_atlas H (f x)) (chart_mem_atlas H (f y))
  have h := (mem_groupoid_of_pregroupoid.mp hb).1
  change ContDiffOn 𝕜 n (I ∘ b ∘ I.symm) (I.symm ⁻¹' b.source ∩ range I) at h
  change ContDiffOn 𝕜 n (I ∘ e ∘ I.symm) (I.symm ⁻¹' e.source ∩ range I)
  exact h.congr_mono (fun z hz => congrArg I (hEq hz.1)) (fun _ hz => ⟨hsub hz.1, hz.2⟩)

private theorem extChartAt_liftedChartedSpace (x : X) :
    let : ChartedSpace H X := hf.liftedChartedSpace
    (extChartAt I x : X → V) = (extChartAt I (f x) : Y → V) ∘ f := by
  intro
  funext a
  exact congrArg I (hf.liftedChart_apply x a)

/-- The local homeomorphism is smooth in the lifted charts. -/
theorem contMDiff_liftedChartedSpace :
    let : ChartedSpace H X := hf.liftedChartedSpace
    ContMDiff I I n f := by
  intro _ x
  rw [contMDiffAt_iff_target, ← hf.extChartAt_liftedChartedSpace I x]
  exact ⟨hf.continuous.continuousAt, contMDiffAt_extChartAt⟩

variable {Z J : Type*} [TopologicalSpace Z] [TopologicalSpace J] [ChartedSpace J Z]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] (IZ : ModelWithCorners 𝕜 U J)

/-- A continuous map to the lift is smooth if its projection is smooth. -/
theorem contMDiffAt_liftedChartedSpace_iff {g : Z → X} {z : Z} (hg : ContinuousAt g z) :
    let : ChartedSpace H X := hf.liftedChartedSpace
    ContMDiffAt IZ I n g z ↔ ContMDiffAt IZ I n (f ∘ g) z := by
  intro
  rw [contMDiffAt_iff_target (f := g), contMDiffAt_iff_target (f := f ∘ g),
    hf.extChartAt_liftedChartedSpace I (g z), comp_assoc]
  exact and_congr_left fun _ => iff_of_true hg (hf.continuous.continuousAt.comp hg)

end IsLocalHomeomorph

namespace MonoidHom

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [ChartedSpace H Y] [Group X] [Group Y] [IsTopologicalGroup X]
  (p : X →* Y) (hp : IsLocalHomeomorph p)
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (I : ModelWithCorners 𝕜 V H) {n : ℕ∞ω} [LieGroup I n Y]

/-- A local-homeomorphism homomorphism from a topological group to a Lie group
gives the source a Lie group structure in the lifted charts. -/
theorem lieGroup_liftedChartedSpace :
    let : ChartedSpace H X := hp.liftedChartedSpace
    LieGroup I n X := by
  intro
  have hproj : ContMDiff I I n p := hp.contMDiff_liftedChartedSpace I
  refine { toIsManifold := hp.isManifold_liftedChartedSpace I, contMDiff_mul := ?_,
           contMDiff_inv := ?_ }
  · intro z
    apply (hp.contMDiffAt_liftedChartedSpace_iff I (I.prod I)
      continuous_mul.continuousAt).mpr
    change ContMDiffAt (I.prod I) I n (fun a : X × X => p (a.1 * a.2)) z
    simp only [map_mul]
    exact ((hproj.comp contMDiff_fst).mul (hproj.comp contMDiff_snd)).contMDiffAt
  · intro x
    apply (hp.contMDiffAt_liftedChartedSpace_iff I I continuous_inv.continuousAt).mpr
    change ContMDiffAt I I n (fun a : X => p a⁻¹) x
    simp only [map_inv]
    exact hproj.inv.contMDiffAt

end MonoidHom
