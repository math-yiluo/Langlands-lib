import Langlands.Stabilization.Local.Weighted.EquivariantStatement

/-! # Finite height cutoffs for the invariant weighted integral -/

open Classical Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {A : Type*} [AddCommGroup A] {D : HeightChart G A} {ι : Type*} (O : OrbitalChart D ι)

private theorem component_class (y : A) (f : SchwartzBruhat G) :
    O.component y (O.ofCompact (O.compact.classOf f)) =
      O.compact.classOf (D.compactCut (HeightChart.point y) f) := rfl

private theorem cut_slice (y z : A) (f : D.ac) :
    D.compactCut (HeightChart.point y) (D.slice z f) = if y = z then D.slice y f else 0 := by
  split_ifs with he
  · subst z
    apply Subtype.ext
    funext g
    change HeightChart.point y (D.height g) * (HeightChart.point y (D.height g) * f.val g) =
      HeightChart.point y (D.height g) * f.val g
    by_cases h : D.height g = y <;> simp [HeightChart.point, h]
  · apply Subtype.ext
    funext g
    change HeightChart.point y (D.height g) * (HeightChart.point z (D.height g) * f.val g) = 0
    by_cases h : D.height g = y <;> simp [HeightChart.point, h, he]

private theorem cutoff (S : Finset A) (y : A) (hy : y ∈ S) (f : D.ac) :
    D.compactCut (HeightChart.point y) (∑ z ∈ S, D.slice z f) = D.slice y f := by
  rw [map_sum]
  simp only [cut_slice, Finset.sum_ite_eq, hy, ite_true]

private theorem component_cutoff (S : Finset A) (y : A) (hy : y ∈ S) (x : O.almost.Q) :
    O.component y (O.ofCompact (∑ z ∈ S, O.component z x)) = O.component y x := by
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective x
  change O.component y (O.ofCompact (∑ z ∈ S, O.compact.classOf (D.slice z f))) =
    O.compact.classOf (D.slice y f)
  rw [← map_sum, component_class, cutoff S y hy]

variable {O} {U U' : Dist O.almost}

/-- Finite height dependence is preserved by sums: take the union of the two sets. -/
theorem FiniteComponents.add (h : FiniteComponents O U) (h' : FiniteComponents O U') :
    FiniteComponents O (U + U') := by
  obtain ⟨S, hs⟩ := h
  obtain ⟨T, ht⟩ := h'
  refine ⟨S ∪ T, fun x hx => ?_⟩
  rw [LinearMap.add_apply, hs x (fun y hy => hx y (Finset.mem_union_left _ hy)),
    ht x (fun y hy => hx y (Finset.mem_union_right _ hy)), add_zero]

/-- Finite height dependence is preserved by scalar multiples, with the same set. -/
theorem FiniteComponents.smul (h : FiniteComponents O U) (c : ℂ) :
    FiniteComponents O (c • U) := by
  obtain ⟨S, hs⟩ := h
  exact ⟨S, fun x hx => by rw [LinearMap.smul_apply, hs x hx, smul_zero]⟩

private theorem value_cutoff {S : Finset A}
    (hs : ∀ x, (∀ y ∈ S, O.component y x = 0) → U x = 0) (x : O.almost.Q) :
    U x = U (O.ofCompact (∑ y ∈ S, O.component y x)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine hs _ fun y hy => ?_
  rw [map_sub, component_cutoff O S y hy, sub_self]

/-- Two functionals on almost compact orbital classes with finite height dependence
that agree on compact classes are equal. -/
theorem FiniteComponents.ext (h : FiniteComponents O U) (h' : FiniteComponents O U')
    (he : U.comp O.ofCompact = U'.comp O.ofCompact) : U = U' := by
  obtain ⟨S, hs⟩ := h
  obtain ⟨T, ht⟩ := h'
  apply LinearMap.ext
  intro x
  have a := value_cutoff (O := O) (U := U) (S := S ∪ T)
    (fun t ht' => hs t fun y hy => ht' y (Finset.mem_union_left _ hy)) x
  have b := value_cutoff (O := O) (U := U') (S := S ∪ T)
    (fun t ht' => ht t fun y hy => ht' y (Finset.mem_union_right _ hy)) x
  exact a.trans ((LinearMap.congr_fun he _).trans b.symm)

private theorem extend_at (T : Dist O.compact) (S : Finset A)
    (hs : ∀ f : SchwartzBruhat G, (∀ y ∈ S, D.compactCut (HeightChart.point y) f = 0) →
      T (O.compact.classOf f) = 0) :
    FiniteComponents O (T.comp (∑ y ∈ S, O.component y)) ∧
    (T.comp (∑ y ∈ S, O.component y)).comp O.ofCompact = T := by
  constructor
  · refine ⟨S, fun x hx => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_eq_zero hx, map_zero]
  · apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective x
    change T ((∑ y ∈ S, O.component y) (O.ofCompact (O.compact.classOf f))) =
      T (O.compact.classOf f)
    rw [LinearMap.sum_apply]
    change T (∑ y ∈ S, O.compact.classOf (D.slice y (D.includeTest f))) =
      T (O.compact.classOf f)
    rw [← map_sum]
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine hs _ fun y hy => ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (cutoff S y hy (D.includeTest f))

/-- MW II.1.6: the quotient recursion on compact representatives and the
finite-height criterion for its extension to almost compact orbital classes. -/
theorem equivariantLaws : EquivariantLaws := by
  intro G _ _ _ _ _ _ A _ D ι O V _ _ Λ _ L J φ I h T
  have eval : ∀ γ f, T γ (O.compact.classOf f) = J γ f - ∑ l, I l γ (φ l f) := by
    intro γ f
    change weightedDifference J φ I γ f = _
    simp only [weightedDifference, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.dualMap_apply]
  refine ⟨eval, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro _ γ f
    rw [eval, Fintype.sum_empty, sub_zero]
  · intro hf
    unfold FiniteHeights at hf
    choose S hs using hf
    let E (γ : V) := (T γ).comp (∑ y ∈ S γ, O.component y)
    have he (γ : V) : FiniteComponents O (E γ) ∧ (E γ).comp O.ofCompact = T γ :=
      extend_at (T γ) (S γ) (hs γ)
    let U : V →ₗ[ℂ] Dist O.almost :=
      { toFun := E
        map_add' := by
          intro x y
          apply (he _).1.ext ((he x).1.add (he y).1)
          rw [(he _).2, LinearMap.add_comp, (he x).2, (he y).2, map_add]
        map_smul' := by
          intro c x
          change E (c • x) = c • E x
          apply (he _).1.ext ((he x).1.smul c)
          rw [(he _).2, LinearMap.smul_comp, (he x).2, map_smul] }
    refine ⟨U, he, fun U' hu => LinearMap.ext fun γ => ?_⟩
    exact (hu γ).1.ext (he γ).1 ((hu γ).2.trans (he γ).2.symm)
  · rintro ⟨U, hu, _⟩ γ
    obtain ⟨⟨S, hs⟩, he⟩ := hu γ
    refine ⟨S, fun f hf => ?_⟩
    change T γ (O.compact.classOf f) = 0
    rw [← he, LinearMap.comp_apply]
    apply hs
    intro y hy
    rw [component_class, hf y hy, map_zero]
  · intro U hu γ S hs x
    have he := extend_at (T γ) S hs
    rw [(hu γ).1.ext he.1 ((hu γ).2.trans he.2.symm), LinearMap.comp_apply,
      LinearMap.sum_apply]

end Langlands.Stabilization.Local.Weighted
