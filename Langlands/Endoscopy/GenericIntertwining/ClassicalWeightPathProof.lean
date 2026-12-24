import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath
import Langlands.Endoscopy.GenericIntertwining.CorootFibresProof
import Langlands.Endoscopy.Classical.TitsInvarianceProof
import Langlands.Endoscopy.Classical.TitsRootActionProof

/-! # The signed lattice construction of the dual weight path -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar
open scoped Classical Pointwise

namespace ClassicalWeight

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}

lemma restrict_eval (α y : Lattice n) (hy : y ∈ L.splitCenter) :
    restrict L α y = dotProduct α y := ite_eq_left hy

lemma level_mem (h : L.Standard) : L.level ∈ L.splitCenter :=
  ⟨h.2.2, fun _ hα => (Finset.mem_filter.mp hα).2⟩

lemma restrict_zero_iff (h : L.Standard) {α : Lattice n} (hα : α ∈ positive k n) :
    restrict L α = 0 ↔ α ∈ L.pos := by
  constructor
  · intro he
    apply Finset.mem_filter.mpr
    exact ⟨hα, (restrict_eval α _ (level_mem h)).symm.trans (congrFun he L.level)⟩
  · intro hlev
    funext y
    by_cases hy : y ∈ L.splitCenter
    · rw [restrict_eval α y hy]
      exact hy.2 α hlev
    · exact ite_eq_right hy

lemma eval_level_pos (h : L.Standard) {β : Weight n} (hβ : β ∈ positiveWeights L) :
    0 < β L.level := by
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp him
  rw [restrict_eval α L.level (level_mem h)]
  exact lt_of_le_of_ne (h.1 α hα) fun he =>
    hne ((restrict_zero_iff h hα).mpr (Finset.mem_filter.mpr ⟨hα, he.symm⟩))

theorem disjoint (h : L.Standard) : Disjoint (positiveWeights L) (-positiveWeights L) := by
  rw [Finset.disjoint_left]
  intro β hβ hn
  have hp := eval_level_pos h hβ
  have hm := eval_level_pos h (Finset.mem_neg'.mp hn)
  rw [Pi.neg_apply] at hm
  exact (neg_nonpos.mpr hp.le).not_gt hm

/-- Preservation of the split lattice follows from Galois equivariance,
transport of the positive Levi system and orthogonality. -/
theorem center_iff (ha : L.Relative M a) (hinj : Function.Injective a.act)
    (ho : ∀ α y, dotProduct (a.act α) (a.act y) = dotProduct α y) (y : Lattice n) :
    a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter := by
  constructor
  · intro hy
    refine ⟨hinj ((ha.2.1 y).trans hy.1), fun α hα => ?_⟩
    rw [← ho α y]
    apply hy.2
    rw [← ha.2.2]
    exact Finset.mem_image_of_mem _ hα
  · intro hy
    constructor
    · rw [← ha.2.1, hy.1]
    intro γ hγ
    rw [← ha.2.2] at hγ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    rw [ho, hy.2 α hα]

theorem exists_transport (ha : L.Relative M a) (hbij : Function.Bijective a.act)
    (ho : ∀ α y, dotProduct (a.act α) (a.act y) = dotProduct α y) :
    ∃ u : Weight n →+ Weight n, Transport L M a u := by
  let j := Equiv.ofBijective a.act hbij
  let u : Weight n →+ Weight n :=
    { toFun := fun f y => f (j.symm y)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he (f : Weight n) (y) : u f (a.act y) = f y := congrArg f (j.symm_apply_apply y)
  have hc := center_iff ha hbij.1 ho
  refine ⟨u, hc, he, fun α => ?_⟩
  funext z
  obtain ⟨y, rfl⟩ := hbij.2 z
  rw [he]
  change (if a.act y ∈ M.splitCenter then dotProduct (a.act α) (a.act y) else 0) =
    (if y ∈ L.splitCenter then dotProduct α y else 0)
  rw [hc, ho]

theorem Transport.step {u : Weight n →+ Weight n} (h : Transport L M a u)
    (hs : ∀ α ∈ positive k n ∪ -positive k n, a.act α ∈ positive k n ∪ -positive k n) :
    CorootFibres.Step (positive k n) (restrict L) (restrict M) a.act u := by
  refine ⟨hs, h.comm, fun β hβ he => (Finset.mem_erase.mp hβ).1 ?_⟩
  funext y
  rw [← h.eval β y, he]
  rfl

lemma based (h : L.Standard) (ha : L.Relative M a) :
    ∀ α ∈ positive k n, restrict L α = 0 → a.act α ∈ positive k n := by
  intro α hα h₀
  have hm : a.act α ∈ M.pos := by
    rw [← ha.2.2]
    exact Finset.mem_image_of_mem _ ((restrict_zero_iff h hα).mp h₀)
  exact (Finset.mem_filter.mp hm).1

/-- A signed orthogonal map fixing split central cocharacters preserves restriction. -/
theorem symmetry {g : Signed n} (hinj : Function.Injective g.act)
    (ho : ∀ α y, dotProduct (g.act α) (g.act y) = dotProduct α y)
    (hs : ∀ α ∈ positive k n ∪ -positive k n, g.act α ∈ positive k n ∪ -positive k n)
    (hf : ∀ y ∈ L.splitCenter, g.act y = y) :
    CorootFibres.Symmetry (positive k n) (restrict L) g.act := by
  refine ⟨hinj, hs, fun α => ?_⟩
  funext y
  by_cases hy : y ∈ L.splitCenter
  · rw [restrict_eval _ y hy, restrict_eval _ y hy]
    simpa only [hf y hy] using ho α y
  · exact (ite_eq_right hy).trans (ite_eq_right hy).symm

/-- Given the signed root action and the centrality criterion for invariant
subsets, the two paths and all their cocharacters can be chosen together. -/
theorem realize (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
    (ha : L.Relative M a) (hb : M.Relative N b)
    (hp : Disjoint (positive k n) (-positive k n))
    (hbij : ∀ g : Signed n, Function.Bijective g.act)
    (ho : ∀ (g : Signed n) (α y), dotProduct (g.act α) (g.act y) = dotProduct α y)
    (hs : ∀ g : Signed n, g.valid k → ∀ α ∈ positive k n ∪ -positive k n,
      g.act α ∈ positive k n ∪ -positive k n)
    (hfixed : ∀ S : Finset (Lattice n), S ⊆ returning k a b →
      (∀ g : Signed n, CorootFibres.Symmetry (positive k n) (restrict L) g.act →
        S.image g.act = S) → (∑ α ∈ S, α) ∈ L.splitCenter) :
    ∃ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter),
      Realizes L M N a b P x c := by
  obtain ⟨u, hu⟩ := exists_transport ha (hbij a) (ho a)
  obtain ⟨v, hv⟩ := exists_transport hb (hbij b) (ho b)
  obtain ⟨hm₁, hm₂, him, hf⟩ := corootFibres (positive k n) (restrict L) (restrict M)
    (restrict N) a.act b.act u v hp (disjoint hL) (disjoint hM) (disjoint hN)
    (hu.step (hs a ha.1)) (hv.step (hs b hb.1)) (based hL ha)
  let P : Path (Weight n) := ⟨positiveWeights L, positiveWeights M, positiveWeights N,
    disjoint hL, disjoint hM, disjoint hN, u, v, hm₁, hm₂⟩
  let S (β : Weight n) := (returning k a b).filter (fun α => restrict L α = β)
  have hmem (β) (hβ : β ∈ P.returning) : (∑ α ∈ S β, α) ∈ L.splitCenter := by
    apply hfixed (S β) (Finset.filter_subset _ _)
    exact fun g hg => (hf β hβ).2 g.act hg
  have hx : defect k a b ∈ L.splitCenter := by
    have maps : ∀ α ∈ returning k a b, restrict L α ∈ P.returning := by
      intro α hα
      change restrict L α ∈ CorootFibres.weights _ _ _ _ u v
      rw [← him]
      exact Finset.mem_image_of_mem _ hα
    unfold defect
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun α => α)]
    exact L.splitCenter.sum_mem hmem
  let c : Weight n → L.splitCenter := fun β =>
    if hβ : β ∈ P.returning then ⟨∑ α ∈ S β, α, hmem β hβ⟩ else 0
  refine ⟨P, ⟨_, hx⟩, c, rfl, rfl, rfl, hu, hv, rfl, him, fun β hβ => (hf β hβ).1, ?_⟩
  intro β hβ
  simp only [c, hβ, dite_true, S]

end ClassicalWeight

open ClassicalWeight

theorem classicalWeightPath_of_invariance (hr : RootActionStatement)
    (hi : InvarianceStatement) : ClassicalWeightPathStatement := by
  intro k n L M N hL hM hN a b ha hb
  have bij (g : Signed n) := (hr n g).2.2.2.2.1
  have orth (g : Signed n) := (hr n g).2.2.2.2.2.1
  have signed (g : Signed n) := (hr n g).2.2.2.2.2.2 k
  apply realize hL hM hN ha hb (signed a).1 bij orth (fun g hg => ((signed g).2 hg).2.2)
  intro S _ hS
  apply (hi k n L M N hL hM hN a b ha hb).2.2 S
  intro g hg
  exact hS g (symmetry (bij g).1 (orth g) hg.2.1 hg.1)

theorem classicalWeightPath : ClassicalWeightPathStatement :=
  classicalWeightPath_of_invariance rootAction invariance

end Langlands.Endoscopy.GenericIntertwining
