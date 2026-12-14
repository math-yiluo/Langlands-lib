import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Haar measure of finite cylinders with compact open tail -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
namespace Langlands.BaseChange.Unitary

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X]

/-- Haar measure assigning the specified positive finite mass to a compact open set. -/
def similitudeLevelHaar (U : Set X) (hc : IsCompact U) (ho : IsOpen U) (hne : U.Nonempty)
    (c : ℝ≥0∞) : Measure X :=
  c • Measure.haarMeasure (⟨⟨U, hc⟩, ho.interior_eq.symm ▸ hne⟩ : TopologicalSpace.PositiveCompacts X)

theorem similitudeLevelHaar_apply (U : Set X) (hc : IsCompact U) (ho : IsOpen U)
    (hne : U.Nonempty) (c : ℝ≥0∞) : similitudeLevelHaar U hc ho hne c U = c := by
  let K : TopologicalSpace.PositiveCompacts X := ⟨⟨U, hc⟩, ho.interior_eq.symm ▸ hne⟩
  change (c • Measure.haarMeasure K) K = c
  rw [Measure.smul_apply, smul_eq_mul, Measure.haarMeasure_self, mul_one]

theorem similitudeLevelHaar_isHaar (U : Set X) (hc : IsCompact U) (ho : IsOpen U)
    (hne : U.Nonempty) {c : ℝ≥0∞} (h : c ≠ 0) (h' : c ≠ ∞) :
    (similitudeLevelHaar U hc ho hne c).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ h h'

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]

/-- A finite family of projections admitting independent lifts has the expected
cylinder volumes once the full compact open product has the correct mass. -/
theorem similitudeLevelHaar_cylinder (p : ∀ i, X →ₜ* G i)
    (hlift : ∀ i (z : G i), ∃ x : X, p i x = z ∧ ∀ j, j ≠ i → p j x = 1)
    (K : ∀ i, OpenSubgroup (G i)) (hc : ∀ i, IsCompact (K i : Set (G i)))
    (μ : Measure X) [μ.IsHaarMeasure] (ν : ∀ i, Measure (G i)) [∀ i, (ν i).IsHaarMeasure]
    (T : Finset ι) (hμ : μ {x | ∀ i, p i x ∈ K i} = ∏ i ∈ T, ν i (K i))
    (A : ∀ i, Set (G i)) (hA : ∀ i ∈ T, MeasurableSet (A i)) :
    μ {x | (∀ i ∈ T, p i x ∈ A i) ∧ (∀ i ∉ T, p i x ∈ K i)} = ∏ i ∈ T, ν i (A i) := by
  classical
  let Y := ∀ i : T, G i
  let q : X → Y := fun x i => p i x
  let Z : Subgroup X := {
    carrier := {x | ∀ i ∉ T, p i x ∈ K i}
    one_mem' := fun i _ => by rw [map_one]; exact (K i).one_mem
    mul_mem' := fun hx hy i hi => by rw [map_mul]; exact (K i).mul_mem (hx i hi) (hy i hi)
    inv_mem' := fun hx i hi => by rw [map_inv]; exact (K i).inv_mem (hx i hi) }
  have hq : Measurable q := Measurable.of_eval fun i : T => (p i).continuous.measurable
  let ρ := (μ.restrict (Z : Set X)).map q
  have hρ (s : Set Y) (hs : MeasurableSet s) : ρ s = μ (q ⁻¹' s ∩ Z) := by
    unfold ρ
    rw [Measure.map_apply hq hs, Measure.restrict_apply (hq hs)]
  have hsurj (y : Y) : ∃ x ∈ Z, q x = y := by
    have aux (s : Finset T) : ∃ x ∈ Z, ∀ i : T, q x i = if i ∈ s then y i else 1 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, Z.one_mem, fun i => by simp [q]⟩
      | @insert i s hi ih =>
        obtain ⟨x, hx, ex⟩ := ih
        obtain ⟨a, ha, ea⟩ := hlift i (y i)
        have h : a ∈ Z := by
          intro j hj
          rw [ea j (fun e => hj (e.symm ▸ i.2))]
          exact (K j).one_mem
        refine ⟨a * x, Z.mul_mem h hx, fun j => ?_⟩
        rw [show q (a * x) j = p j a * q x j from map_mul (p j) _ _, ex j]
        by_cases e : j = i
        · subst j; simp [hi, ha]
        · simp [e, ea j (fun h => e (Subtype.ext h))]
    obtain ⟨x, hx, ex⟩ := aux Finset.univ
    exact ⟨x, hx, funext fun i => by simpa using ex i⟩
  have : ρ.IsMulLeftInvariant := by
    constructor
    intro y
    obtain ⟨x, hx, rfl⟩ := hsurj y
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs, hρ _ (measurable_const_mul _ hs), hρ _ hs,
      ← measure_preimage_mul μ x (q ⁻¹' s ∩ Z)]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, Z.mul_mem_cancel_left hx]
    rw [show q (x * z) = q x * q z by funext i; exact map_mul (p i) _ _]
  let C := Set.univ.pi (fun i : T => (K i : Set (G i)))
  have hC : IsCompact C := isCompact_univ_pi fun i => hc i
  have ho : IsOpen C := isOpen_set_pi Set.finite_univ fun i _ => (K i).isOpen
  let W : TopologicalSpace.PositiveCompacts Y := ⟨⟨C, hC⟩, by
    rw [ho.interior_eq]; exact ⟨1, fun i _ => (K i).one_mem⟩⟩
  let σ : Measure Y := Measure.pi fun i : T => ν i
  have hσ (B : ∀ i, Set (G i)) : σ (Set.univ.pi fun i : T => B i) = ∏ i ∈ T, ν i (B i) := by
    unfold σ
    rw [Measure.pi_pi]
    exact Finset.prod_coe_sort (s := T) (f := fun i => ν i (B i))
  have he : ρ W = σ W := by
    change ρ C = σ C
    rw [hρ _ ho.measurableSet, hσ (fun i => (K i : Set (G i))), ← hμ]
    congr 1
    ext x
    exact ⟨fun h i => by by_cases hi : i ∈ T; exact h.1 ⟨i, hi⟩ trivial; exact h.2 i hi,
      fun h => ⟨fun i _ => h i, fun i _ => h i⟩⟩
  have : ρ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior ρ W
    W.isCompact W.interior_nonempty (he ▸ (ho.measure_pos σ ⟨1, fun i _ => (K i).one_mem⟩).ne')
    (he ▸ hC.measure_lt_top.ne)
  have hEq : ρ = σ := by
    calc ρ = ρ W • Measure.haarMeasure W := Measure.haarMeasure_unique _ _
         _ = σ W • Measure.haarMeasure W := by rw [he]
         _ = σ := (Measure.haarMeasure_unique _ _).symm
  rw [← hσ A, ← hEq, hρ _ (MeasurableSet.univ_pi fun i => hA i i.2)]
  congr 1
  ext x
  exact ⟨fun h => ⟨fun i _ => h.1 i i.2, h.2⟩, fun h => ⟨fun i hi => h.1 ⟨i, hi⟩ trivial, h.2⟩⟩

end Langlands.BaseChange.Unitary
