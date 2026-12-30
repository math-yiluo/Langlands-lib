import Langlands.Endoscopy.SimultaneousTransfer.StrongCut

/-! # Gluing stable tests over compact families of strong rows -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- The nonzero matching sums admit a compact set of representatives up to
central translation and geometric conjugacy of the auxiliary rows. -/
def CompactRows (f : X.tests.Test) : Prop :=
  ∃ K : Set (A.N.rows Y.E), IsCompact K ∧ ∀ d : A.N.rows Y.E, A.rows.row d f ≠ 0 →
    ∃ b ∈ K, ∃ c, geometricConjugate Y.φ (Y.E.includeCenter c * b.val.val) d.val.val

variable [CharZero F] (f : X.tests.Test)

/-- The set where one stable test solves the matching equations. -/
def agreement (g : Y.tests.Test) : Set (A.N.rows Y.E) :=
  {d | Y.tests.orbital d.val g = A.rows.row d f}

theorem saturated_agreement (g : Y.tests.Test) : A.Saturated (A.agreement f g) :=
  fun d b c h => A.transport matchingCovariance d b c h f g

theorem clopen_agreement (var : A.SliceVariation) (g : Y.tests.Test) :
    IsClopen (A.agreement f g) := by
  have hl : IsLocallyConstant (fun p : Regular Y.φ => Y.tests.orbital p g) :=
    stableLocal Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
  have hr : IsLocallyConstant (fun d : A.N.rows Y.E => Y.tests.orbital d.val g) :=
    hl.comp_continuous continuous_subtype_val
  simpa only [agreement, sub_eq_zero] using
    (hr.comp₂ (A.locallyConstant_rows var f) (· - ·)).isClopen_fiber 0

/-- A single equation at a nonzero sum can be solved by a test supported
over the strong locus if all such sums lie over its interior. -/
theorem strong_at (hi : ∀ b : A.N.rows Y.E, A.rows.row b f ≠ 0 →
    Y.E.project b.val.val ∈ interior A.N.strongLocus) (d : A.N.rows Y.E) :
    ∃ g : Y.tests.Test, (∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      d ∈ A.agreement f g := by
  by_cases hd : A.rows.row d f = 0
  · exact ⟨0, fun y hy => (hy rfl).elim, (map_zero _).trans hd.symm⟩
  have hs : Y.projectedClass d.val ⊆ interior A.N.strongLocus := by
    rintro x ⟨y, hy, rfl⟩
    change geometricConjugate Y.φ d.val.val y at hy
    have hm := A.N.strong_geometric (Y.E.geometric_project hy) d.property
    let b : A.N.rows Y.E := ⟨⟨y, Y.E.regular_of_strong A.N hm⟩, hm⟩
    apply hi b
    intro hb
    have h := A.transport matchingCovariance b d 1 (by rw [map_one, one_mul]; exact hy.symm)
      f 0 ((map_zero _).trans hb.symm)
    exact hd (h.symm.trans (map_zero _))
  obtain ⟨g, hg⟩ := A.finite_matches matchingCovariance (fun _ : Unit => d) f
  obtain ⟨b, he, hb⟩ := Y.localize d.val g isOpen_interior hs
  exact ⟨b, fun y hy => interior_subset (hb y hy), he.trans (hg ())⟩

/-- Gluing preserves every equation solved by any test in the family,
and solves all equations with zero right hand side. -/
theorem glue_strong (var : A.SliceVariation) {I : Type*} (g : I → Y.tests.Test)
    (hg : ∀ i y, (g i).val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) (t : Finset I) :
    ∃ b : Y.tests.Test, (∀ y, b.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      ∀ d : A.N.rows Y.E, (A.rows.row d f = 0 ∨ ∃ i ∈ t, d ∈ A.agreement f (g i)) →
        d ∈ A.agreement f b := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, fun y hy => (hy rfl).elim, ?_⟩
    intro d hd
    have h : A.rows.row d f = 0 := by simpa using hd
    exact (map_zero _).trans h.symm
  | @insert i t _ ih =>
    obtain ⟨b, hb, he⟩ := ih
    have hu := A.saturated_agreement f (g i)
    have hc := A.clopen_agreement f var (g i)
    obtain ⟨a, ha, ha₁, ha₂⟩ := hu.exists_cut hc (g i) (hg i)
    obtain ⟨c, hc', hc₁, hc₂⟩ := hu.compl.exists_cut hc.compl b hb
    refine ⟨a + c, ?_, ?_⟩
    · intro y hy
      by_cases h : a.val y = 0
      · apply hb y (hc' y _)
        intro h'
        apply hy
        change a.val y + c.val y = 0
        rw [h, h', add_zero]
      exact hg i y (ha y h)
    intro d hd
    change Y.tests.orbital d.val (a + c) = A.rows.row d f
    rw [map_add]
    by_cases h : d ∈ A.agreement f (g i)
    · rw [ha₁ d h, hc₂ d (fun h' => h' h), add_zero]
      exact h
    rw [ha₂ d h, hc₁ d h, zero_add]
    apply he d
    rcases hd with hd | ⟨j, hj, hd⟩
    · exact Or.inl hd
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (h hd).elim
    exact Or.inr ⟨j, hj, hd⟩

theorem transfer_strong (var : A.SliceVariation) (hk : A.CompactRows f)
    (hi : ∀ d : A.N.rows Y.E, A.rows.row d f ≠ 0 → Y.E.project d.val.val ∈ interior A.N.strongLocus) :
    ∃ g : Y.tests.Test, (∀ y, g.val y ≠ 0 → Y.E.project y ∈ A.N.strongLocus) ∧
      ∀ d : A.N.rows Y.E, Y.tests.orbital d.val g = A.rows.row d f := by
  classical
  obtain ⟨K, hc, hs⟩ := hk
  choose g hg he using A.strong_at f hi
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun d => A.agreement f (g d))
    (fun d => (A.clopen_agreement f var (g d)).isOpen)
    (fun d _ => Set.mem_iUnion.mpr ⟨d, he d⟩)
  obtain ⟨b, hb, hm⟩ := A.glue_strong f var g hg t
  refine ⟨b, hb, fun d => hm d ?_⟩
  by_cases hd : A.rows.row d f = 0
  · exact Or.inl hd
  obtain ⟨q, hq, c, h⟩ := hs d hd
  obtain ⟨i, hi', hqi⟩ := Set.mem_iUnion₂.mp (ht hq)
  exact Or.inr ⟨i, hi', A.saturated_agreement f (g i) q d c h hqi⟩

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
