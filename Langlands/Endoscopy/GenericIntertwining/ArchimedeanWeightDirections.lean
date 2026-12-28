import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeGrading

/-! # Wall directions from the split central lattice and transported levels -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive LiftScalar ClassicalTits ClassicalWeight
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical Pointwise

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S U V : ParabolicPair R} {a : WeylLift S U} {b : WeylLift U V}
  {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}

/-- At the integral split centre, every positive absolute coroot outside
the Levi gives the values of an actual root up to positive scaling. -/
def ReadsRoots (L : Levi κ n) (H : Lattice n → S.splitPart) : Prop :=
  ∀ α ∈ positive κ n, restrict L α ≠ 0 →
    ∃ γ : Module.Dual ℝ S.splitPart, S.IsRoot γ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ L.splitCenter, γ (H y) = r * (dotProduct α y : ℤ)

namespace ReadsRoots

variable {H : Lattice n → S.splitPart} (h : ReadsRoots L H)

include h in
private theorem exists_root (β : Weight n) (hβ : β ∈ positiveWeights L) :
    ∃ γ : Module.Dual ℝ S.splitPart, S.IsRoot γ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ L.splitCenter, γ (H y) = r * β y := by
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨γ, hg, r, hr, he⟩ := h α hα hne
  exact ⟨γ, hg, r, hr, fun y hy => by rw [he y hy, restrict_eval α y hy]⟩

/-- Choose the root on the positive side and use its negative on the opposite side. -/
def root (β : Weight n) : Module.Dual ℝ S.splitPart :=
  if hp : β ∈ positiveWeights L then (h.exists_root β hp).choose
  else if hn : -β ∈ positiveWeights L then -(h.exists_root (-β) hn).choose else 0

theorem root_neg (hL : L.Standard) (β : Weight n) : h.root (-β) = -h.root β := by
  by_cases hp : β ∈ positiveWeights L
  · have hn : -β ∉ positiveWeights L := fun hn =>
      Finset.disjoint_left.mp (ClassicalWeight.disjoint hL) hp (Finset.mem_neg'.mpr hn)
    simp [root, hp, hn]
  · by_cases hn : -β ∈ positiveWeights L <;> simp [root, hp, hn]

theorem root_spec (hL : L.Standard) {β : Weight n}
    (hβ : β ∈ positiveWeights L ∪ -positiveWeights L) :
    S.IsRoot (h.root β) ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ L.splitCenter, h.root β (H y) = r * β y := by
  rcases Finset.mem_union.mp hβ with hp | hn
  · rw [root, dite_eq_left hp]
    exact (h.exists_root β hp).choose_spec
  obtain ⟨δ, hd, rfl⟩ := Finset.mem_neg.mp hn
  rw [h.root_neg hL, root, dite_eq_left hd]
  obtain ⟨hg, r, hr, he⟩ := (h.exists_root δ hd).choose_spec
  refine ⟨S.isRoot_neg hg, r, hr, fun y hy => ?_⟩
  rw [LinearMap.neg_apply, he y hy, Pi.neg_apply, Int.cast_neg, mul_neg]

private theorem level_sign (hL : L.Standard) {β : Weight n}
    (hβ : β ∈ positiveWeights L ∪ -positiveWeights L) :
    β ∈ positiveWeights L ↔ 0 < β L.level := by
  refine ⟨eval_level_pos hL, fun hp => ?_⟩
  rcases Finset.mem_union.mp hβ with hpos | hneg
  · exact hpos
  have hn := eval_level_pos hL (Finset.mem_neg'.mp hneg)
  rw [Pi.neg_apply] at hn
  exact False.elim (hp.not_ge (neg_pos.mp hn).le)

private theorem back_mem {f : Weight n →+ Weight n} (ht : Transport L M p f)
    {y : Lattice n} (hy : y ∈ M.splitCenter) : p.inverse.act y ∈ L.splitCenter := by
  rw [← ht.center, p.act_inverse_act]
  exact hy

private theorem back_eval {f : Weight n →+ Weight n} (ht : Transport L M p f)
    (β : Weight n) (y : Lattice n) : f β y = β (p.inverse.act y) := by
  simpa only [p.act_inverse_act] using ht.eval β (p.inverse.act y)

variable (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (e₁ : S.regularElement = H L.level)
  (e₂ : a.split U.regularElement = H (p.inverse.act M.level))
  (e₃ : a.split (b.split V.regularElement) = H (p.inverse.act (q.inverse.act N.level)))

/-- The three direction tests follow from the ordinary integral levels.
The inverse signed actions pull the last two levels back to the source. -/
def rays : P.Rays (labeling S) (baseLabel S) (atLift a ha) ((atLift a ha).follow b hb) where
  dir β := S.rootRay (h.root β)
  neg β _ := by rw [h.root_neg hL]; simp [ParabolicPair.rootRay]
  start β hβ := by
    rw [Path.support, hP.first] at hβ
    obtain ⟨hg, r, hr, he⟩ := h.root_spec hL hβ
    change β ∈ P.P₁ ↔ S.rootRay (h.root β) ∈ (baseLabel S).lift.positiveDirections
    rw [hP.first, level_sign hL hβ, (baseLabel S).lift.mem_positiveDirections hg]
    change 0 < β L.level ↔ 0 < h.root β S.regularElement
    rw [e₁, he _ (level_mem hL), mul_pos_iff_of_pos_left hr, Int.cast_pos]
  middle β hβ := by
    have hm := P.maps₁ β hβ
    rw [Path.support, hP.first] at hβ
    rw [hP.middle] at hm
    obtain ⟨hg, r, hr, he⟩ := h.root_spec hL hβ
    change P.w₁ β ∈ P.P₂ ↔ S.rootRay (h.root β) ∈ a.positiveDirections
    rw [hP.middle, level_sign hM hm, a.mem_positiveDirections hg]
    rw [e₂, he _ (back_mem hP.step₁ (level_mem hM)), mul_pos_iff_of_pos_left hr,
      Int.cast_pos, back_eval hP.step₁]
  finish β hβ := by
    have hn := P.maps₂ _ (P.maps₁ β hβ)
    rw [Path.support, hP.first] at hβ
    rw [hP.last] at hn
    obtain ⟨hg, r, hr, he⟩ := h.root_spec hL hβ
    change P.w₂ (P.w₁ β) ∈ P.P₃ ↔ S.rootRay (h.root β) ∈
      ((atLift a ha).follow b hb).lift.positiveDirections
    rw [hP.last, level_sign hN hn, ((atLift a ha).follow b hb).lift.mem_positiveDirections hg]
    change 0 < P.w₂ (P.w₁ β) N.level ↔ 0 < h.root β (a.split (b.split V.regularElement))
    rw [e₃, he _ (back_mem hP.step₁ (back_mem hP.step₂ (level_mem hN))),
      mul_pos_iff_of_pos_left hr, Int.cast_pos, back_eval hP.step₂, back_eval hP.step₁]

end ReadsRoots
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
