import Langlands.Representation.CuspidalInduction.PanelFlip

/-! Move the segment into a selected chart with the first change
of apartment, and reverse it. The support need only be invariant. -/
noncomputable section
namespace CuspidalInduction
universe u v w
variable {T : Type v} [TopologicalSpace T] {line : T → T → ℝ → T}
    {seg : T → T → Set T} (D : Segments line seg)

include D in
theorem Segments.reverse_mem {x z t : T} (p : t ∈ seg x z) : t ∈ seg z x := by
  rw [D.range] at p ⊢
  obtain ⟨s,hs,rfl⟩ := p
  have he := D.portion z x 1 (Set.right_mem_Icc.mpr zero_le_one)
    0 (Set.left_mem_Icc.mpr zero_le_one) s hs
  rw [D.finish,D.start] at he
  refine ⟨1-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,?_⟩
  rw [show 1-s = 1+s*(0-1) by ring,← he]

include D in
theorem Segments.to_chart {G : Type u} [Group G] [MulAction G T]
    (equiv : ∀ (g : G) a b r, r ∈ Set.Icc (0:ℝ) 1 →
      line (g • a) (g • b) r = g • line a b r)
    {R : Set T} (inv : ∀ g : G, ∀ x ∈ R, g • x ∈ R)
    {y z : T} {g : G} (fix : g • y = y)
    (path : seg z y ⊆ R) : seg y (g • z) ⊆ R := by
  intro t ht
  have p := D.reverse_mem ht
  rw [D.range,← fix] at p
  obtain ⟨r,hr,rfl⟩ := p
  rw [equiv g _ _ _ hr]
  apply inv
  apply path
  rw [D.range]
  exact ⟨r,hr,rfl⟩

end CuspidalInduction
