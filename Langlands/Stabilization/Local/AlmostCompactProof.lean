import Langlands.Stabilization.Local.AlmostCompact

/-! # Compact height slices and uniform levels -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.HeightChart
open HarmonicAnalysis HarishChandraSchwartz

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [AddCommGroup A] (D : HeightChart G A)

theorem height_bi {k l : G} (hk : k ∈ D.kernel) (hl : l ∈ D.kernel) (g : G) :
    D.height (k * g * l) = D.height g := by
  change D.linear (Additive.ofMul k) = 0 at hk
  change D.linear (Additive.ofMul l) = 0 at hl
  change D.origin + D.linear (Additive.ofMul k + Additive.ofMul g + Additive.ofMul l) = _
  rw [map_add, map_add, hk, hl, zero_add, add_zero]
  rfl

@[simp] theorem cut_apply (b : A → ℂ) (f : G → ℂ) (g : G) :
    D.cut b f g = b (D.height g) * f g := rfl

@[simp] theorem compactCut_apply (b : A → ℂ) (f : SchwartzBruhat G) (g : G) :
    D.compactCut b f g = b (D.height g) * f g := rfl

theorem cut_point (f : G → ℂ) (b : A → ℂ) (y : A) :
    D.cut (point y) (D.cut b f) = b y • D.cut (point y) f := by
  funext g
  by_cases hy : D.height g = y <;> simp [point, hy]

theorem cut_finite (f : G → ℂ) (b : A → ℂ) (hb : (Function.support b).Finite) :
    D.cut b f = ∑ y ∈ hb.toFinset, b y • D.cut (point y) f := by
  funext g
  rw [Finset.sum_apply]
  by_cases hg : b (D.height g) = 0
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    intro y hy
    have hne : D.height g ≠ y := by
      rintro rfl
      exact (hb.mem_toFinset.mp hy) hg
    simp [point, hne]
  rw [Finset.sum_eq_single_of_mem (D.height g) (hb.mem_toFinset.mpr hg)]
  · simp [point]
  intro y _ hy
  simp [point, Ne.symm hy]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]

@[simp] theorem slice_apply (y : A) (f : D.ac) (g : G) :
    D.slice y f g = point y (D.height g) * f.val g := rfl

@[simp] theorem slice_includeTest (y : A) (f : SchwartzBruhat G) :
    D.slice y (D.includeTest f) = D.compactCut (point y) f := rfl

theorem uniform_cut (f : D.ac) : ∃ K : CompactOpenSubgroup G, ∀ b : A → ℂ,
    D.cut b f ∈ D.ac ∧ IsBiInvariant K.toSubgroup (D.cut b f) := by
  obtain ⟨K, hf⟩ := f.property.1
  let L : CompactOpenSubgroup G := ⟨K.1 ⊓ D.kernel, K.2.inter_right D.kernel.isClosed⟩
  refine ⟨L, fun b => ?_⟩
  have hi : IsBiInvariant L.toSubgroup (D.cut b f) := by
    intro k hk l hl g
    rw [cut_apply, D.height_bi hk.2 hl.2, hf k hk.1 l hl.1, cut_apply]
  refine ⟨⟨⟨L, hi⟩, fun y => ?_⟩, hi⟩
  rw [D.cut_point]
  exact Submodule.smul_mem _ _ (f.property.2 y)

theorem glue (F : A → SchwartzBruhat G) (hF : ∃ K : CompactOpenSubgroup G,
    ∀ y, IsBiInvariant K.toSubgroup (F y)) :
    ∃! f : D.ac, ∀ y, D.slice y f = D.compactCut (point y) (F y) := by
  let f : G → ℂ := fun g => F (D.height g) g
  obtain ⟨K, hK⟩ := hF
  let L : CompactOpenSubgroup G := ⟨K.1 ⊓ D.kernel, K.2.inter_right D.kernel.isClosed⟩
  have hi : IsBiInvariant L.toSubgroup f := by
    intro k hk l hl g
    dsimp only [f]
    rw [D.height_bi hk.2 hl.2, hK _ k hk.1 l hl.1]
  have he (y : A) : D.cut (point y) f = (D.compactCut (point y) (F y) : G → ℂ) := by
    funext g
    by_cases hg : D.height g = y <;> simp [point, f, hg]
  have hf : f ∈ D.ac := by
    refine ⟨⟨L, hi⟩, fun y => ?_⟩
    rw [he]
    exact Subtype.property _
  refine ⟨⟨f,hf⟩, fun y => Subtype.ext (he y), fun h hh => ?_⟩
  apply Subtype.ext
  funext g
  have e := congrArg (fun φ : SchwartzBruhat G => φ g) (hh (D.height g))
  simpa [point] using e

theorem almostCompact : AlmostCompactStatement.{u,v} := by
  intro G _ _ _ _ _ _ A _ D
  refine ⟨fun f => ⟨fun hf => ⟨hf.1, fun b hb => ?_⟩, fun hf => ⟨hf.1, fun y => ?_⟩⟩,
    D.uniform_cut, D.glue⟩
  · rw [D.cut_finite f b hb]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hf.2 y)
  · apply hf.2
    apply (Set.finite_singleton y).subset
    intro z hz
    by_contra h
    exact hz (ite_eq_right h)

end Langlands.Stabilization.Local.HeightChart
