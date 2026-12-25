import Langlands.Stabilization.Local.CompactClass

/-! # Proof of the compact class criterion for almost compact orbital classes (MW VIII.4.2) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.OrbitalChart
open HarmonicAnalysis Endoscopy.SimultaneousTransfer HeightChart

universe u v w

/-- Two orbital classes with the same value under every orbital form are equal: their
difference lies in the common kernel of the forms. -/
private theorem tests_ext {A : Tests.{u,w}} {x y : A.Q} (h : ∀ i, A.eval i x = A.eval i y) :
    x = y := by
  rw [← sub_eq_zero]
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective A.kernel (x - y)
  rw [← hf, Submodule.Quotient.mk_eq_zero, Tests.kernel, Submodule.mem_iInf]
  intro i
  have hz : A.eval i (x - y) = 0 := by rw [map_sub, h i, sub_self]
  rw [← hf] at hz
  exact LinearMap.mem_ker.mpr hz

section
variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} (O : OrbitalChart D ι)

/-- The slice at `y` of a compact test is its cutoff by the indicator of the height `y`. -/
private theorem slice_includeTest (y : B) (g : SchwartzBruhat M) :
    D.slice y (D.includeTest g) = D.compactCut (point y) g := by
  apply Subtype.ext
  funext m
  rfl

omit [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
private theorem compactCut_apply (b : B → ℂ) (g : SchwartzBruhat M) (m : M) :
    (D.compactCut b g).val m = b (D.height m) * g.val m := rfl

/-- A compact class and its image among the almost compact classes have the same
orbital values. -/
private theorem eval_ofCompact (i : ι) (c : O.compact.Q) :
    O.almost.eval i (O.ofCompact c) = O.compact.eval i c := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective O.compact.kernel c
  change O.value i (D.slice (O.ht i) (D.includeTest g)) = O.value i g
  rw [slice_includeTest, O.atHeight]
  simp [point]

/-- The component at height `y` keeps the orbital values of height `y` and kills the
others. -/
private theorem eval_component (y : B) (i : ι) (x : O.almost.Q) :
    O.compact.eval i (O.component y x) = point y (O.ht i) * O.almost.eval i x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective O.almost.kernel x
  change O.value i (D.slice y f) = point y (O.ht i) * O.value i (D.slice (O.ht i) f)
  by_cases h : O.ht i = y
  · rw [h]; simp [point]
  have e : D.compactCut (point y) (D.slice y f) = D.slice y f := by
    apply Subtype.ext
    funext g
    change point y (D.height g) * (point y (D.height g) * f.val g) =
      point y (D.height g) * f.val g
    by_cases hg : D.height g = y <;> simp [point, hg]
  rw [← e, O.atHeight]
  simp [point, h]

/-- Part 1 of the statement: reconstruction from finitely many height components. -/
private theorem reconstruct (x : O.almost.Q) (S : Finset B)
    (hS : ∀ i : ι, O.ht i ∉ S → O.almost.eval i x = 0) :
    x = O.ofCompact (∑ y ∈ S, O.component y x) := by
  apply tests_ext
  intro i
  rw [eval_ofCompact, map_sum]
  simp only [eval_component]
  rw [← Finset.sum_mul]
  simp only [point]
  rw [Finset.sum_ite_eq]
  by_cases h : O.ht i ∈ S
  · simp [h]
  · simp [h, hS i h]

omit [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
/-- A compactly supported test meets only finitely many heights: the height is locally
constant, so it maps the compact support onto a compact subset of the discrete group
`B`. -/
private theorem finite_heights (g : SchwartzBruhat M) :
    (D.height '' tsupport g.val).Finite := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hloc : IsLocallyConstant D.height :=
    D.loc.comp (fun a => D.origin + a)
  exact (g.hasCompactSupport.isCompact.image hloc.continuous).finite_of_discrete

/-- The class of a compact test vanishes at every height that its support does not
meet. -/
private theorem vanish_of_compact (c : O.compact.Q) :
    ∃ S : Finset B, ∀ i : ι, O.ht i ∉ S → O.almost.eval i (O.ofCompact c) = 0 := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective O.compact.kernel c
  refine ⟨(finite_heights (D := D) g).toFinset, fun i hi => ?_⟩
  rw [eval_ofCompact]
  change O.value i g = 0
  let b : B → ℂ := fun y => if y ∈ (finite_heights (D := D) g).toFinset then 1 else 0
  have e : D.compactCut b g = g := by
    apply Subtype.ext
    funext m
    rw [compactCut_apply]
    by_cases hm : m ∈ tsupport g.val
    · have : D.height m ∈ (finite_heights (D := D) g).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨m, hm, rfl⟩
      change (if D.height m ∈ (finite_heights (D := D) g).toFinset then (1 : ℂ) else 0) * _ = _
      rw [ite_eq_left this, one_mul]
    · have h0 : g.val m = 0 := image_eq_zero_of_notMem_tsupport hm
      simp [h0]
  rw [← e, O.atHeight]
  change (if O.ht i ∈ (finite_heights (D := D) g).toFinset then (1 : ℂ) else 0) * _ = 0
  rw [ite_eq_right hi, zero_mul]

end

/-- Mœglin–Waldspurger VIII.4.2: an almost compact orbital class whose orbital values
vanish outside finitely many heights is the class of a compact test, and these are
exactly the classes in the image of the compact classes. -/
theorem compactClass : CompactClassStatement.{u,v,w} := by
  intro M _ _ _ _ _ _ B _ D ι O
  refine ⟨fun x S hS => reconstruct O x S hS, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact vanish_of_compact O c
  · rintro ⟨S, hS⟩
    exact ⟨_, (reconstruct O x S hS).symm⟩

end Langlands.Stabilization.Local.OrbitalChart
