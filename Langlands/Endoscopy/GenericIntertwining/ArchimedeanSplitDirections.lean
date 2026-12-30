import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedPath
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

/-! # Separation of positive coroot directions on the full split centre -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical Pointwise

variable {n : ℕ} {κ : Kind} {L : Levi κ n}

private theorem coroot_bound {y : Lattice n} (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1)
    {x : Lattice n} (hx : x ∈ positive κ n) : dotProduct x y ≤ 2 := by
  rcases Coroot.positive_iff.mp hx with ⟨i, j, _, rfl⟩ | ⟨_, i, j, _, rfl⟩ |
    ⟨_, i, rfl⟩ | ⟨_, i, rfl⟩
  · simp only [axis, sub_dotProduct, single_dotProduct, one_mul]
    exact sub_le_iff_le_add.mpr (by have := hy i; have := hy j; omega)
  · simp only [axis, add_dotProduct, single_dotProduct, one_mul]
    have := hy i
    have := hy j
    omega
  · simp only [axis, add_dotProduct, single_dotProduct, one_mul]
    have := hy i
    omega
  · simp only [axis, single_dotProduct, one_mul]
    have := hy i
    omega

private theorem coroot_max {x : Lattice n} (hx : x ∈ positive κ n) :
    ∃ y : Lattice n, 0 < dotProduct x y ∧
      ∀ z ∈ positive κ n, dotProduct z y ≤ dotProduct x y := by
  have aux (y : Lattice n) (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) (he : dotProduct x y = 2) :
      0 < dotProduct x y ∧ ∀ z ∈ positive κ n, dotProduct z y ≤ dotProduct x y := by
    rw [he]
    exact ⟨by decide, fun _ hz => coroot_bound hy hz⟩
  rcases Coroot.positive_iff.mp hx with ⟨i, j, hij, rfl⟩ | ⟨_, i, j, hij, rfl⟩ |
    ⟨_, i, rfl⟩ | ⟨rfl, i, rfl⟩
  · refine ⟨axis i - axis j, aux _ ?_ ?_⟩
    · intro l
      simp only [axis, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> omega
    · simp [axis, hij.ne, hij.ne']
  · refine ⟨axis i + axis j, aux _ ?_ ?_⟩
    · intro l
      simp only [axis, Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · simp [axis, hij.ne, hij.ne']
  · refine ⟨axis i, aux _ ?_ ?_⟩
    · intro l
      simp only [axis, Pi.single_apply]
      split_ifs <;> omega
    · simp [axis]
  · refine ⟨axis i, by simp [axis], ?_⟩
    intro z hz
    rcases Coroot.positive_iff.mp hz with ⟨j, l, hjl, rfl⟩ | ⟨_, j, l, hjl, rfl⟩ |
      ⟨he, _⟩ | ⟨_, j, rfl⟩
    · simp only [axis, sub_dotProduct, single_dotProduct, one_mul, Pi.single_apply]
      split_ifs <;> omega
    · simp only [axis, add_dotProduct, single_dotProduct, one_mul, Pi.single_apply]
      split_ifs <;> omega
    · cases he
    · simp only [axis, single_dotProduct, one_mul, Pi.single_apply]
      split_ifs <;> omega

private theorem weight_max (h : L.splitCenter = ⊤) {β : Weight n}
    (hβ : β ∈ positiveWeights L) :
    ∃ y ∈ L.splitCenter, 0 < β y ∧ ∀ γ ∈ positiveWeights L, γ y ≤ β y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
  obtain ⟨y, hp, hm⟩ := coroot_max hx
  have hy : y ∈ L.splitCenter := by rw [h]; trivial
  refine ⟨y, hy, ?_⟩
  rw [restrict_eval _ _ hy]
  refine ⟨hp, ?_⟩
  intro γ hγ
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hγ).2
  rw [restrict_eval _ _ hy]
  exact hm z hz

section Rays

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {H : Lattice n → S.splitPart}
  (J : ReadsRoots L H) (hL : L.Standard) (e : S.regularElement = H L.level)
  (h : L.splitCenter = ⊤)

include hL e h in
private theorem ReadsRoots.degree_le {β γ : Weight n} (hβ : β ∈ positiveWeights L)
    (hγ : γ ∈ positiveWeights L) (he : S.rootRay (J.root β) = S.rootRay (J.root γ)) :
    ((levelDegree L γ).val : ℝ) ≤ ((levelDegree L β).val : ℝ) := by
  obtain ⟨y, hy, hp, hm⟩ := weight_max h hβ
  have hb := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hy
  have hg := J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hy
  rw [he] at hb
  have hr : 0 < S.rootRay (J.root γ) (H y) := by
    apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α := ℝ) (levelDegree L β).val)
    rw [hb]
    exact_mod_cast hp
  rw [← mul_le_mul_iff_left₀ hr, hb, hg]
  exact_mod_cast hm γ hγ

/-- Direction read from a weight, used on the positive weights. -/
def ReadsRoots.positiveRay (β : Weight n) : Module.Dual ℝ S.splitPart :=
  S.rootRay (J.root β)

include hL e h in
theorem ReadsRoots.ray_injective {β γ : Weight n} (hβ : β ∈ positiveWeights L)
    (hγ : γ ∈ positiveWeights L) (he : J.positiveRay β = J.positiveRay γ) :
    β = γ := by
  unfold ReadsRoots.positiveRay at he
  have hd := le_antisymm (J.degree_le hL e h hγ hβ he.symm) (J.degree_le hL e h hβ hγ he)
  funext y
  have hy : y ∈ L.splitCenter := by rw [h]; trivial
  have hb := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hy
  have hg := J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hy
  rw [he, hd] at hb
  exact_mod_cast hb.symm.trans hg

end Rays

namespace PinnedPath

variable {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q) (e : ℝˣ)

local notation "D" => Z.grading H e

theorem grading_fibre (h : L.splitCenter = ⊤) {β : Weight n} (hβ : β ∈ H.P.P₁) :
    (D).weights.fibre ((D).weights.dir β) = {β} := by
  have hs : β ∈ H.P.support := Finset.mem_union_left _ hβ
  have hp := ((D).weights.start β hs).mp hβ
  ext γ
  rw [Path.Rays.fibre, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hm, he⟩ => ?_, by rintro rfl; exact ⟨hs, rfl⟩⟩
  have hγ := ((D).weights.start γ hm).mpr (he.symm ▸ hp)
  rw [H.weights.first] at hβ hγ
  exact Z.root.readsRoots.ray_injective Z.hL (Z.root.regular Z.hL) h hγ hβ he

theorem grading_singleton (h : L.splitCenter = ⊤) {β : Weight n} (hβ : β ∈ H.P.P₁)
    (B : Weight n → WallBlock) :
    ((D).spectrum B).blocks ((D).weights.dir β) = ⟨[((D).degree β, B β)]⟩ := by
  have hp := ((D).weights.start β (Finset.mem_union_left _ hβ)).mp hβ
  rw [RelativeGrading.spectrum, Path.Rays.graded_blocks _ _ _ hp,
    Path.Rays.spectrum, Z.grading_fibre H e h hβ, Finset.toList_singleton]
  rfl

end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
