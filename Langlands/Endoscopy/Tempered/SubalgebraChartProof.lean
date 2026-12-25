import Langlands.Endoscopy.Tempered.SubalgebraChartStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialSubalgebra
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Exponential maps detect subalgebra membership near zero -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation Metric

universe f g y v

/-- The ambient and subalgebra charts on a common ball have compatible inverses. -/
theorem eventually_exp_mem_iff {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CharZero F] {A : Type*} [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A]
    [CompleteSpace A] (S : Subalgebra F A) (hc : IsClosed (S : Set A)) :
    ∀ᶠ x in 𝓝 (0 : A), exp x ∈ S ↔ x ∈ S := by
  obtain ⟨r,hr,h⟩ := smallExponentialSubalgebra (F := F) (A := A)
  obtain ⟨e, he⟩ := (h r hr le_rfl).2 S hc
  obtain ⟨a, ha⟩ := (h r hr le_rfl).2 ⊤ (by simp)
  filter_upwards [closedBall_mem_nhds (0 : A) hr] with x hx
  constructor
  · intro hs
    have hx' : exp x - 1 ∈ closedBall (0 : A) r := by
      rw [← ha ⟨x,hx,by simp⟩]
      exact (a _).property.1
    obtain ⟨y,hy⟩ := e.surjective ⟨exp x - 1, hx', S.sub_mem hs S.one_mem⟩
    have hxy : (y : A) = x := by
      have ha' : a ⟨y.val,y.property.1,by simp⟩ = a ⟨x,hx,by simp⟩ := by
        apply Subtype.ext
        rw [ha, ha]
        change exp y.val - 1 = exp x - 1
        rw [← he y, hy]
      exact congrArg Subtype.val (a.injective ha')
    exact hxy ▸ y.property.2
  · intro hs
    have hsub : exp x - 1 ∈ S := by
      rw [← he ⟨x,hx,hs⟩]
      exact (e _).property.2
    simpa using S.add_mem hsub S.one_mem

private theorem restrict_chart {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph X Z) (U : Set X) (V : Set Z) [Nonempty U] [Nonempty V]
    (h : ∀ x ∈ e.source, e x ∈ V ↔ x ∈ U) :
    ∃ f : OpenPartialHomeomorph U V, f.source = Subtype.val ⁻¹' e.source ∧
      ∀ x ∈ f.source, (f x : Z) = e x := by
  let f (x : U) := Function.invFun (@Subtype.val Z (· ∈ V)) (e x)
  let g (z : V) := Function.invFun (@Subtype.val X (· ∈ U)) (e.symm z)
  have hf (x : U) (hx : x.val ∈ e.source) : (f x : Z) = e x :=
    Function.invFun_eq ⟨⟨_, (h _ hx).mpr x.property⟩,rfl⟩
  have hg (z : V) (hz : z.val ∈ e.target) : (g z : X) = e.symm z := by
    apply Function.invFun_eq
    refine ⟨⟨_, (h _ (e.map_target hz)).mp ?_⟩,rfl⟩
    rw [e.right_inv hz]
    exact z.property
  have hfs (x : U) (hx : x.val ∈ e.source) : (f x : Z) ∈ e.target := by
    rw [hf x hx]; exact e.map_source hx
  have hgs (z : V) (hz : z.val ∈ e.target) : (g z : X) ∈ e.source := by
    rw [hg z hz]; exact e.map_target hz
  let E : OpenPartialHomeomorph U V := {
    toFun := f
    invFun := g
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := fun {x} hx => hfs x hx
    map_target' := fun {z} hz => hgs z hz
    left_inv' := fun {x} hx => Subtype.ext (by rw [hg _ (hfs x hx), hf x hx, e.left_inv hx])
    right_inv' := fun {z} hz => Subtype.ext (by rw [hf _ (hgs z hz), hg z hz, e.right_inv hz])
    continuousOn_toFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr hf)
    continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)).congr hg)
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val }
  exact ⟨E, rfl, hf⟩

/-- Restrict a chart to the subgroup and linear subspace defined by the same subalgebra. -/
theorem subalgebraChart : SubalgebraChartStatement.{f,g,y,v} := by
  intro F _ _ _ A _ _ _ _ G _ _ Y _ _ _ i ρ e he h₀ hrep S P W hc hp hw
  have ht : Tendsto e (𝓝 0) (𝓝 1) := h₀ ▸ (e.continuousAt he).tendsto
  have hi : Tendsto i (𝓝 0) (𝓝 0) := (map_zero i) ▸ i.continuous.continuousAt.tendsto
  have h : ∀ᶠ x in 𝓝 (0 : Y), e x ∈ P ↔ x ∈ W := by
    filter_upwards [ht.eventually hp, hi.eventually (eventually_exp_mem_iff S hc),
      e.open_source.mem_nhds he] with x hx hx' hx''
    rw [hx, hrep _ hx'', hx', hw]
  obtain ⟨V, hv, ho, hv₀⟩ := mem_nhds_iff.mp h
  obtain ⟨f,hf,hf'⟩ := restrict_chart (e.restrOpen V ho) (W : Set Y) (P : Set G)
    (fun _ hx => hv hx.2)
  have hm : 0 ∈ f.source := hf.symm ▸ (show ((0 : W) : Y) ∈ (e.restrOpen V ho).source from ⟨he,hv₀⟩)
  refine ⟨f,hm,Subtype.ext ((hf' _ hm).trans h₀), fun x hx => ⟨?_, hf' x hx⟩⟩
  rw [hf] at hx
  exact hx.1

end Langlands.Endoscopy.Tempered
