import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProjectedRay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSignedTrace

/-! # Absolute lines as directions in any chamber on the full split centre -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

variable {n : ℕ} {κ : Kind} {L : Levi κ n}

namespace RootModel

theorem restrict_positive (h : L.splitCenter = ⊤) {α : Lattice n} (ha : α ∈ positive κ n) :
    restrict L α ∈ positiveWeights L := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ ha⟩
  intro hz
  have he := restrict_injective h (hz.trans (map_zero (restrict L)).symm)
  subst α
  exact Coroot.neg_not_pos ha (by simpa using ha)

theorem restrict_signed {α : Lattice n} (ha : α ∈ positive κ n ∪ -positive κ n)
    (hne : restrict L α ≠ 0) : restrict L α ∈ positiveWeights L ∪ -positiveWeights L := by
  rcases Finset.mem_union.mp ha with h | h
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ h⟩)
  · apply Finset.mem_union_right
    rw [Finset.mem_neg', ← map_neg]
    exact Finset.mem_erase.mpr ⟨by rw [map_neg]; exact neg_ne_zero.mpr hne,
      Finset.mem_image_of_mem _ (Finset.mem_neg'.mp h)⟩

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S T : ParabolicPair R} (J : RootModel L S) (hL : L.Standard) (h : L.splitCenter = ⊤)
  (hs : SplitShape L S) (hd : EvenEntries L R)

local notation "Ω" => positive κ n ∪ -positive κ n

/-- Direction of an absolute line in the level normalization. -/
def absoluteRay (α : Lattice n) : Module.Dual ℝ S.splitPart :=
  S.rootRay (J.readsRoots.root (restrict L α))

include hL in
theorem absoluteRay_neg (α : Lattice n) : J.absoluteRay (-α) = -J.absoluteRay α := by
  simp only [absoluteRay, map_neg, J.readsRoots.root_neg hL, ParabolicPair.rootRay,
    LinearMap.neg_apply, abs_neg, smul_neg]

include hL h in
theorem absoluteRoot {α : Lattice n} (ha : α ∈ Ω) :
    S.IsRoot (J.readsRoots.root (restrict L α)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y : Lattice n,
        J.readsRoots.root (restrict L α) (J.matrices.eval y) = r * (dotProduct α y : ℤ) := by
  have hm : restrict L α ∈ positiveWeights L ∪ -positiveWeights L := by
    rcases Finset.mem_union.mp ha with hp | hn
    · exact Finset.mem_union_left _ (restrict_positive h hp)
    · apply Finset.mem_union_right
      rw [Finset.mem_neg', ← map_neg]
      exact restrict_positive h (Finset.mem_neg'.mp hn)
  obtain ⟨hr, r, hp, he⟩ := J.readsRoots.root_spec hL hm
  refine ⟨hr, r, hp, fun y => ?_⟩
  have hy : y ∈ L.splitCenter := by rw [h]; trivial
  rw [he y hy, restrict_eval _ _ hy]

include hL h in
private theorem absoluteRay_positive {α : Lattice n} (ha : α ∈ positive κ n) :
    0 < J.absoluteRay α S.regularElement := by
  have hm := restrict_positive h ha
  obtain ⟨hr, r, hp, he⟩ := J.readsRoots.root_spec hL (Finset.mem_union_left _ hm)
  rw [absoluteRay, S.rootRay_pos hr, J.regular hL, he _ (level_mem hL)]
  exact mul_pos hp (by exact_mod_cast eval_level_pos hL hm)

include hL h in
private theorem absoluteRay_inj : Set.InjOn J.absoluteRay ↑(Ω) := by
  have hp {α β : Lattice n} (ha : α ∈ positive κ n) (hb : β ∈ positive κ n)
      (he : J.absoluteRay α = J.absoluteRay β) : α = β :=
    restrict_injective h (J.readsRoots.ray_injective hL (J.regular hL) h
      (restrict_positive h ha) (restrict_positive h hb) he)
  have hn {α β : Lattice n} (ha : α ∈ positive κ n) (hb : -β ∈ positive κ n)
      (he : J.absoluteRay α = J.absoluteRay β) : False := by
    have h1 := J.absoluteRay_positive hL h ha
    have h2 := J.absoluteRay_positive hL h hb
    rw [he] at h1
    rw [J.absoluteRay_neg hL, LinearMap.neg_apply, neg_pos] at h2
    exact h1.not_gt h2
  intro α ha β hb he
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hp ha hb he
  · exact (hn ha (Finset.mem_neg'.mp hb) he).elim
  · exact (hn hb (Finset.mem_neg'.mp ha) he.symm).elim
  · apply neg_injective
    exact hp (Finset.mem_neg'.mp ha) (Finset.mem_neg'.mp hb)
      (by rw [J.absoluteRay_neg hL, J.absoluteRay_neg hL, he])

include hL h hs hd in
theorem absoluteRay_bijOn : Set.BijOn J.absoluteRay ↑(Ω) S.rootDirections.roots := by
  refine ⟨fun α ha => ⟨_, (J.absoluteRoot hL h ha).1, rfl⟩, J.absoluteRay_inj hL h, ?_⟩
  intro δ hδ
  by_cases hp : δ ∈ (labeling S).pos (baseLabel S)
  · obtain ⟨α, ha, _, he⟩ := J.positive_direction hL hs hd hp
    exact ⟨α, Finset.mem_union_left _ ha, he⟩
  · have hn := (((labeling S).chamber (baseLabel S)).neg_mem hδ).mpr hp
    obtain ⟨α, ha, _, he⟩ := J.positive_direction hL hs hd hn
    refine ⟨-α, Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨α, ha, rfl⟩), ?_⟩
    change J.absoluteRay α = -δ at he
    rw [J.absoluteRay_neg hL, he, neg_neg]

variable (a : WeylLift T S)

/-- The same directions normalized at the source of a lift, which can use
an arbitrary regular element. -/
def rayAt (α : Lattice n) : Module.Dual ℝ T.splitPart :=
  S.mapDirection T a.split (J.absoluteRay α)

include hL h in
theorem rayAt_eq {α : Lattice n} (ha : α ∈ Ω) : J.rayAt a α =
    T.rootRay (a.split.symm.dualMap (J.readsRoots.root (restrict L α))) :=
  ParabolicPair.mapDirection_rootRay a.split (J.absoluteRoot hL h ha).1

include hL h in
theorem rayAt_inverse {α : Lattice n} (ha : α ∈ Ω) :
    T.mapDirection S a.split.symm (J.rayAt a α) = J.absoluteRay α :=
  let hr := (J.absoluteRoot hL h ha).1
  ParabolicPair.mapDirection_inverse a.split hr (a.isRoot_split hr)

include hL h hs hd in
theorem rayAt_bijOn : Set.BijOn (J.rayAt a) ↑(Ω) T.rootDirections.roots := by
  have h₀ := J.absoluteRay_bijOn hL h hs hd
  refine ⟨fun α ha => ?_, ?_, ?_⟩
  · rw [J.rayAt_eq hL h a ha]
    exact ⟨_, a.isRoot_split (J.absoluteRoot hL h ha).1, rfl⟩
  · intro α ha β hb he
    apply h₀.2.1 ha hb
    rw [← J.rayAt_inverse hL h a ha, ← J.rayAt_inverse hL h a hb, he]
  · rintro _ ⟨γ, hg, rfl⟩
    have hr : S.IsRoot (a.split.dualMap γ) := a.inverseLift.isRoot_split hg
    obtain ⟨α, ha, he⟩ := h₀.2.2 (show T.mapDirection S a.split.symm (T.rootRay γ) ∈
      S.rootDirections.roots by rw [ParabolicPair.mapDirection_rootRay _ hg]; exact ⟨_, hr, rfl⟩)
    refine ⟨α, ha, ?_⟩
    rw [rayAt, he]
    exact ParabolicPair.mapDirection_inverse a.split.symm hg hr

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
