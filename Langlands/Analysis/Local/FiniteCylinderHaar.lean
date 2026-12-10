import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Haar measure on cylinders in a product of local groups -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands

variable {ι G : Type*} {J : ι → Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)] [∀ i, IsTopologicalGroup (J i)]
  [∀ i, LocallyCompactSpace (J i)] [∀ i, SecondCountableTopology (J i)]
  [∀ i, MeasurableSpace (J i)] [∀ i, BorelSpace (J i)]

/-- In a group with continuous component maps, the Haar mass of a cylinder
relative to the compact open base cylinder is the product of the finitely many
changed local factors. The component map for those factors must be surjective
with the other components in the chosen base subgroups. -/
theorem measure_cylinder_mul_prod (f : ∀ i, G →ₜ* J i) (K : ∀ i, Subgroup (J i))
    (hK : ∀ i, IsCompact (K i : Set (J i)) ∧ IsOpen (K i : Set (J i)))
    (hbaseC : IsCompact {x | ∀ i, f i x ∈ K i}) (hbaseO : IsOpen {x | ∀ i, f i x ∈ K i})
    (s : Finset ι)
    (hlift : ∀ a : ∀ i : s, J i, ∃ x : G, (∀ i : s, f i x = a i) ∧
      ∀ i, i ∉ s → f i x ∈ K i)
    (μ : Measure G) [μ.IsHaarMeasure] (ν : ∀ i, Measure (J i)) [∀ i, (ν i).IsHaarMeasure]
    (U : ∀ i, Set (J i)) (hU : ∀ i, IsOpen (U i))
    (heq : ∀ i, i ∉ s → U i = K i) :
    μ {x | ∀ i, f i x ∈ U i} * (∏ i : s, ν i (K i)) =
      μ {x | ∀ i, f i x ∈ K i} * (∏ i : s, ν i (U i)) := by
  classical
  let H : Subgroup G := {
    carrier := {x | ∀ i, i ∉ s → f i x ∈ K i}
    one_mem' i _ := (map_one (f i)).symm ▸ (K i).one_mem
    mul_mem' {x y} hx hy i hi := by
      rw [map_mul]
      exact (K i).mul_mem (hx i hi) (hy i hi)
    inv_mem' {x} hx i hi := by
      rw [map_inv]
      exact (K i).inv_mem (hx i hi) }
  have hbaseOne : (1 : G) ∈ {x | ∀ i, f i x ∈ K i} := fun i =>
    (map_one (f i)).symm ▸ (K i).one_mem
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hbaseO.mem_nhds hbaseOne) fun _ hx i _ => hx i)
  let j : H →* G := H.subtype
  have hj : Topology.IsOpenEmbedding j := hH.isOpenEmbedding_subtypeVal
  let μH := μ.comap j
  have : μH.IsMulLeftInvariant := IsMulLeftInvariant.comap μ hj.measurableEmbedding
  let p : H →* (∀ i : s, J i) := {
    toFun x i := f i (x : G)
    map_one' := funext fun i => map_one (f i)
    map_mul' x y := funext fun i => map_mul (f i) (x : G) (y : G) }
  have hp : Continuous p := continuous_pi fun i => (f i).continuous.comp continuous_subtype_val
  have hsurj : Surjective p := fun a => by
    obtain ⟨x, hx, hx'⟩ := hlift a
    exact ⟨⟨x, hx'⟩, funext hx⟩
  let push := μH.map p
  have : push.IsMulLeftInvariant := isMulLeftInvariant_map (μ := μH) p.toMulHom hp.measurable hsurj
  let base : Set (∀ i : s, J i) := univ.pi fun i => (K i : Set (J i))
  have hbase : IsOpen base := isOpen_set_pi finite_univ fun i _ => (hK i).2
  have hbaseMeasure (W : ∀ i, Set (J i)) (hW : ∀ i, IsOpen (W i))
      (hWout : ∀ i, i ∉ s → W i = K i) :
      push (univ.pi fun i : s => W i) = μ {x | ∀ i, f i x ∈ W i} := by
    have hB := isOpen_set_pi (A := fun i : s => J i) finite_univ fun i _ => hW i
    rw [show push = (μ.comap j).map p from rfl, Measure.map_apply hp.measurable hB.measurableSet,
      hj.measurableEmbedding.comap_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      by_cases hi : i ∈ s
      · exact hy ⟨i, hi⟩ (mem_univ _)
      · rw [hWout i hi]
        exact y.property i hi
    · intro hx
      refine ⟨⟨x, ?_⟩, fun i _ => hx i, rfl⟩
      intro i hi
      change f i x ∈ (K i : Set (J i))
      rw [← hWout i hi]
      exact hx i
  have hbaseMass : push base = μ {x | ∀ i, f i x ∈ K i} :=
    hbaseMeasure (fun i => (K i : Set (J i))) (fun i => (hK i).2) fun _ _ => rfl
  have : push.IsHaarMeasure := isHaarMeasure_of_isCompact_nonempty_interior
    push base (isCompact_univ_pi fun i => (hK i).1)
    (by rw [hbase.interior_eq]; exact ⟨1, fun i _ => (K i).one_mem⟩)
    (hbaseMass ▸ (hbaseO.measure_pos μ ⟨1, hbaseOne⟩).ne')
    (hbaseMass ▸ hbaseC.measure_lt_top.ne)
  let prodMeasure := Measure.pi fun i : s => ν i
  have hmass (W : ∀ i, Set (J i)) (hW : ∀ i, IsOpen (W i))
      (hWout : ∀ i, i ∉ s → W i = K i) :
      μ {x | ∀ i, f i x ∈ W i} =
        (haarScalarFactor push prodMeasure : ℝ≥0∞) * ∏ i : s, ν i (W i) := by
    rw [← hbaseMeasure W hW hWout]
    have hB := isOpen_set_pi (A := fun i : s => J i) finite_univ fun i _ => hW i
    rw [measure_isHaarMeasure_eq_smul_of_isOpen push prodMeasure hB]
    change (haarScalarFactor push prodMeasure : ℝ≥0∞) *
      Measure.pi (fun i : s => ν i) (univ.pi fun i : s => W i) = _
    rw [Measure.pi_pi]
  change μ {x | ∀ i, f i x ∈ U i} * _ = μ {x | ∀ i, f i x ∈ (K i : Set (J i))} * _
  rw [hmass U hU heq, hmass (fun i => K i) (fun i => (hK i).2) (fun _ _ => rfl)]
  ac_rfl

end Langlands
