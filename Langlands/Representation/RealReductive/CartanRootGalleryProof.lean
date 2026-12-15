import Langlands.Representation.RealReductive.CartanRootGalleryStatement
import Langlands.Representation.RealReductive.CartanWallFactorProof
import Langlands.Representation.RealReductive.OrderedRootWallsProof

open Module
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ))

local notation "I" => Fin (finrank ℂ R.complexLieAlgebra)
local notation "P" => {j : I // 0 < f (B.root j)}
local notation "M" => {j : I // f (B.root j) < 0}

private theorem label_root {i : I} (hi : B.root i ≠ 0) : R.IsCartanRoot h (B.root i) :=
  ⟨hi, (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨_, B.mem i, B.b.ne_zero i⟩⟩

private theorem label_inj {i j : I} (hi : B.root i ≠ 0) (he : B.root j = B.root i) : j = i :=
  (B.unique _ (B.label_root hi)).unique he rfl

private theorem positive_ne (j : P) : B.root j.val ≠ 0 := by
  intro he
  have ht := j.property
  rw [he, map_zero] at ht
  exact lt_irrefl _ ht

private theorem opposite_exists (hh : R.IsThetaStableCartan h) (i : I) (hi : B.root i ≠ 0) :
    ∃ j, B.root j = -B.root i := by
  obtain ⟨q⟩ := (cartanWallFactor R h hh B i).1 hi
  have ha : R.IsCartanRoot h (-B.root i) := ⟨neg_ne_zero.mpr hi,
    (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨_, q.memF, q.triple.f_ne_zero⟩⟩
  exact (B.unique _ ha).exists

private theorem opposite_equiv (hh : R.IsThetaStableCartan h) :
    ∃ e : P ≃ M, ∀ i, B.root (e i).val = -B.root i.val := by
  have hex (i : P) : ∃ j : M, B.root j.val = -B.root i.val := by
    obtain ⟨j, hj⟩ := B.opposite_exists hh i.val (B.positive_ne f i)
    exact ⟨⟨j, by rw [hj, map_neg]; exact neg_lt_zero.mpr i.property⟩, hj⟩
  choose e he using hex
  have hi : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    apply B.label_inj (B.positive_ne f j)
    exact neg_injective ((he i).symm.trans (hij ▸ he j))
  have hs : Function.Surjective e := by
    intro j
    have hj : B.root j.val ≠ 0 := by
      intro heq
      have ht := j.property
      rw [heq, map_zero] at ht
      exact lt_irrefl _ ht
    obtain ⟨i, hi⟩ := B.opposite_exists hh j.val hj
    let k : P := ⟨i, by rw [hi, map_neg]; exact neg_pos.mpr j.property⟩
    refine ⟨k, Subtype.ext (B.label_inj hj ?_)⟩
    rw [he, show B.root k.val = -B.root j.val from hi, neg_neg]
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

private theorem distinct_rays (hh : R.IsThetaStableCartan h) (i j : P) (r : ℝ) (_hr : 0 < r)
    (he : B.root i.val = r • B.root j.val) : i = j := by
  have hri := B.label_root (B.positive_ne f i)
  have hrj := B.label_root (B.positive_ne f j)
  rcases R.hasReducedCartanRoots hh hrj hri he with hsame | hopp
  · exact Subtype.ext (B.label_inj hrj.1 hsame)
  · have ht := i.property
    rw [hopp, map_neg] at ht
    exact (not_lt.mpr (neg_nonpos.mpr j.property.le) ht).elim

private theorem gallery_exists (hh : R.IsThetaStableCartan h)
    (hf : Set.InjOn f (insert 0 (Set.range B.root))) : Nonempty (B.Gallery f) := by
  classical
  obtain ⟨e, he⟩ := B.opposite_equiv f hh
  let a := fun j : P => B.root j.val
  obtain ⟨W⟩ := orderedRootWalls _ P a f (fun j => j.property) (B.distinct_rays f hh)
  have hzero (j : I) (hj : f (B.root j) = 0) : B.root j = 0 :=
    hf (Set.mem_insert_of_mem _ ⟨j, rfl⟩) (Set.mem_insert _ _) (hj.trans (map_zero f).symm)
  have cases' (j : I) : B.root j = 0 ∨ (∃ k, j = (W.order k).val) ∨
      (∃ k, j = (e (W.order k)).val) := by
    rcases lt_trichotomy (f (B.root j)) 0 with hj | hj | hj
    · obtain ⟨k, hk⟩ := (W.order.trans e).surjective ⟨j, hj⟩
      exact .inr (.inr ⟨k, congrArg Subtype.val hk.symm⟩)
    · exact .inl (hzero j hj)
    · obtain ⟨k, hk⟩ := W.order.surjective ⟨j, hj⟩
      exact .inr (.inl ⟨k, congrArg Subtype.val hk.symm⟩)
  have hind (k l) : (W.order k).val = (W.order l).val ↔ k = l :=
    ⟨fun hkl => W.order.injective (Subtype.ext hkl), fun hkl => hkl ▸ rfl⟩
  have hroot (k l) : a (W.order k) = a (W.order l) ↔ k = l :=
    ⟨fun hkl => (hind k l).mp (B.label_inj (B.positive_ne f _) hkl), fun hkl => hkl ▸ rfl⟩
  have hop (k l) : B.root (W.order k).val ≠ -B.root (W.order l).val := by
    intro hk
    have ht := (W.order k).property
    rw [hk, map_neg] at ht
    exact not_lt.mpr (neg_nonpos.mpr (W.order l).property.le) ht
  have hm (k l) : (e (W.order k)).val ≠ (W.order l).val := by
    intro hk
    exact hop l k (hk ▸ he (W.order k))
  refine ⟨⟨_, W.order, W.order.trans e, fun i => he _, W.chamber, W.wall,
    fun i => Classical.choice ((cartanWallFactor R h hh B _).1 (B.positive_ne f (W.order i))),
    W.start, ?_, W.pos, ?_⟩⟩
  · intro j
    rcases cases' j with hj | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [hj]
    · exact iff_of_false (mt (W.pos _ k).mp (not_le.mpr k.isLt))
        (not_lt.mpr (W.order k).property.le)
    · refine iff_of_true ?_ (e (W.order k)).property
      rw [he, map_neg, neg_pos]
      exact (W.neg _ k).mpr k.isLt
  · intro i
    refine ⟨W.wall_zero i, ?_, ?_⟩
    · intro j
      rcases cases' j with hj | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hn : j ≠ (W.order i).val := fun heq => B.positive_ne f _ (heq ▸ hj)
        simp [hj, hn]
      · rw [hind]
        exact (W.pos _ k).trans (by rw [show 0 < W.wall i (B.root (W.order k).val) ↔ i < k
                                          from W.wall_pos i k]; omega)
      · rw [or_iff_left (hm k i), he, map_neg, map_neg, neg_pos, neg_pos]
        exact (W.neg _ k).trans (W.wall_neg i k).symm
    · intro j
      rcases cases' j with hj | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp [hj, B.positive_ne f (W.order i)]
      · rw [or_iff_left (hop k i)]
        exact (W.pos _ k).trans (W.wall_pos i k).symm
      · rw [he, map_neg, map_neg, neg_pos, neg_pos, neg_inj]
        change W.chamber (i.val + 1) (a (W.order k)) < 0 ↔
          W.wall i (a (W.order k)) < 0 ∨ a (W.order k) = a (W.order i)
        rw [W.neg, W.wall_neg, hroot]
        omega

end RealReductiveGroup.CartanRootFrame

/-- Cross each positive root once in the order of its normalized slope. -/
theorem cartanRootGallery {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanRootGalleryStatement R := by
  intro h hh B f hf
  exact B.gallery_exists f hh hf

end Langlands.RealReductive
