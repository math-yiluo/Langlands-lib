import Langlands.Global.HermitianNullCoordinates

/-! # Congruence conditions for Hermitian triples -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    (σ : AlgebraInvolution R D) (a : D) (I : AddSubgroup D)
local notation "V" => (D × D × D)

/-- The additive congruence condition on a column, weighted by the Gram matrix. -/
def frameCongruenceLattice : AddSubgroup V where
  carrier := {x | a * x.1 ∈ I ∧ x.2.1 ∈ I ∧ x.2.2 ∈ I}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change a * (x.1 + y.1) ∈ I ∧ x.2.1 + y.2.1 ∈ I ∧ x.2.2 + y.2.2 ∈ I
    rw [mul_add]
    exact ⟨I.add_mem hx.1 hy.1, I.add_mem hx.2.1 hy.2.1, I.add_mem hx.2.2 hy.2.2⟩
  neg_mem' {x} hx := by
    change a * -x.1 ∈ I ∧ -x.2.1 ∈ I ∧ -x.2.2 ∈ I
    rw [mul_neg]
    exact ⟨I.neg_mem hx.1, I.neg_mem hx.2.1, I.neg_mem hx.2.2⟩

theorem mem_frameCongruenceLattice (x : V) :
    x ∈ frameCongruenceLattice a I ↔ a * x.1 ∈ I ∧ x.2.1 ∈ I ∧ x.2.2 ∈ I := Iff.rfl

/-- The level is closed under both ordinary and weighted products. -/
structure IsFrameCongruenceLevel : Prop where
  symm : σ a = a
  stable : ∀ {x}, x ∈ I → σ x ∈ I
  mul : ∀ {x y}, x ∈ I → y ∈ I → x * y ∈ I
  weighted : ∀ {x y}, x ∈ I → a * y ∈ I → x * y ∈ I

/-- The displacements of the three standard vectors satisfy the column condition. -/
def IsFrameCongruent (g : frameUnitary σ a) : Prop :=
  g.val (1,0,0) - (1,0,0) ∈ frameCongruenceLattice a I ∧
  g.val (0,1,0) - (0,1,0) ∈ frameCongruenceLattice a I ∧
  g.val (0,0,1) - (0,0,1) ∈ frameCongruenceLattice a I

theorem mem_frameCongruenceLattice_iff_pair (x : V) :
    x ∈ frameCongruenceLattice a I ↔
      framePair σ a (1,0,0) x ∈ I ∧ framePair σ a (0,1,0) x ∈ I ∧
      framePair σ a (0,0,1) x ∈ I := by
  simp [mem_frameCongruenceLattice, framePair, and_comm]

variable {σ a I}

namespace IsFrameCongruenceLevel

variable (h : IsFrameCongruenceLevel σ a I)
include h

theorem adjoint_mem {x : D} (hx : a * x ∈ I) : σ x * a ∈ I := by
  simpa only [σ.apply_mul, h.symm] using h.stable hx

theorem pair_mem {x y : V} (hx : x ∈ frameCongruenceLattice a I)
    (hy : y ∈ frameCongruenceLattice a I) : framePair σ a x y ∈ I :=
  I.add_mem (h.weighted (h.adjoint_mem hx.1) hy.1)
    (I.add_mem (h.mul (h.stable hx.2.1) hy.2.2) (h.mul (h.stable hx.2.2) hy.2.1))

theorem inv {g : frameUnitary σ a} (hg : IsFrameCongruent σ a I g) :
    IsFrameCongruent σ a I g⁻¹ := by
  have step (x y : V) (hp : framePair σ a y (g.val x - x) ∈ I) :
      framePair σ a x (g.val.symm y - y) ∈ I := by
    have he := g.property x (g.val.symm y)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [framePair_sub_right, ← he, ← framePair_sub_left, ← framePair_swap σ a h.symm]
    exact h.stable hp
  simp only [IsFrameCongruent, mem_frameCongruenceLattice_iff_pair σ] at hg ⊢
  exact ⟨⟨step _ _ hg.1.1, step _ _ hg.2.1.1, step _ _ hg.2.2.1⟩,
    ⟨step _ _ hg.1.2.1, step _ _ hg.2.1.2.1, step _ _ hg.2.2.2.1⟩,
    ⟨step _ _ hg.1.2.2, step _ _ hg.2.1.2.2, step _ _ hg.2.2.2.2⟩⟩

theorem mapsTo {g : frameUnitary σ a} (hg : IsFrameCongruent σ a I g) :
    MapsTo g.val (frameCongruenceLattice a I) (frameCongruenceLattice a I) := by
  intro x hx
  have step (y : V) (hy : g.val.symm y - y ∈ frameCongruenceLattice a I)
      (hp : framePair σ a y x ∈ I) : framePair σ a y (g.val x) ∈ I := by
    have he := g.property (g.val.symm y) x
    rw [LinearEquiv.apply_symm_apply] at he
    have hm := h.pair_mem hy hx
    rw [framePair_sub_left] at hm
    rw [he, ← sub_add_cancel (framePair σ a (g.val.symm y) x) (framePair σ a y x)]
    exact I.add_mem hm hp
  have hi := h.inv hg
  have hp := (mem_frameCongruenceLattice_iff_pair σ a I x).mp hx
  exact (mem_frameCongruenceLattice_iff_pair σ a I _).mpr
    ⟨step _ hi.1 hp.1, step _ hi.2.1 hp.2.1, step _ hi.2.2 hp.2.2⟩

theorem comp {g k : frameUnitary σ a} (hg : IsFrameCongruent σ a I g)
    (hk : IsFrameCongruent σ a I k) : IsFrameCongruent σ a I (g * k) := by
  have step (x : V) (hx : g.val x - x ∈ frameCongruenceLattice a I)
      (hy : k.val x - x ∈ frameCongruenceLattice a I) :
      g.val (k.val x) - x ∈ frameCongruenceLattice a I := by
    have hm := (frameCongruenceLattice a I).add_mem (h.mapsTo hg hy) hx
    rwa [map_sub, sub_add_sub_cancel] at hm
  exact ⟨step _ hg.1 hk.1, step _ hg.2.1 hk.2.1, step _ hg.2.2 hk.2.2⟩

end IsFrameCongruenceLevel

/-- The subgroup defined by the three weighted column conditions. -/
def frameCongruenceSubgroup (h : IsFrameCongruenceLevel σ a I) : Subgroup (frameUnitary σ a) where
  carrier := {g | IsFrameCongruent σ a I g}
  one_mem' := by simp [IsFrameCongruent]
  mul_mem' := h.comp
  inv_mem' := h.inv

theorem mem_frameCongruenceSubgroup (h : IsFrameCongruenceLevel σ a I)
    (g : frameUnitary σ a) : g ∈ frameCongruenceSubgroup h ↔ IsFrameCongruent σ a I g := Iff.rfl

/-- A common linear map fixing the first vector gives the same plane condition. -/
theorem frameCongruenceSubgroup_plane {t : D}
    (ht : IsUnit t) (h : IsFrameCongruenceLevel σ a I) (k : IsFrameCongruenceLevel σ t I)
    (g : frameUnitary σ a) (f : frameUnitary σ t) (he : g.val = f.val)
    (hf : f.val (1,0,0) = (1,0,0)) :
    g ∈ frameCongruenceSubgroup h ↔ f ∈ frameCongruenceSubgroup k := by
  have hx (x : V) : (f.val x).1 = x.1 := by
    have hp := f.property (1,0,0) x
    rw [hf] at hp
    apply ht.mul_left_cancel
    simpa [framePair] using hp
  simp [mem_frameCongruenceSubgroup, IsFrameCongruent, he, mem_frameCongruenceLattice, hx]

/-- At the null vector, the three coordinates cut out a product of sets. -/
theorem frameCongruenceSubgroup_null (h : IsFrameCongruenceLevel σ a I)
    (ha : IsUnit a) (c : R) (hc : c + c = 1)
    (half : ∀ {x y : D}, x ∈ I → a * y ∈ I → c • (x * y) ∈ I)
    (g : frameNullGroup σ a) :
    g.val ∈ frameCongruenceSubgroup h ↔
      a * ((frameNullLine σ a ha g).val.val - 1) ∈ I ∧
      a * frameNullShift σ a g ∈ I ∧ (frameNullSkew σ a ha h.symm c hc g).val ∈ I := by
  let u := (frameNullLine σ a ha g).val.val
  let p := frameNullShift σ a g
  let q := frameNullMiddle σ a g
  have hd := frameNull_data σ a ha g
  simp only [mem_frameCongruenceSubgroup, IsFrameCongruent, hd.first, hd.fixed, hd.last,
    mem_frameCongruenceLattice, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self,
    Prod.fst_zero, Prod.snd_zero, mul_zero,
    I.zero_mem, and_true, true_and, I.neg_mem_iff]
  change (a * (u - 1) ∈ I ∧ σ p * a * u ∈ I) ∧ (a * p ∈ I ∧ q ∈ I) ↔
    a * (u - 1) ∈ I ∧ a * p ∈ I ∧ q + c • (σ p * a * p) ∈ I
  constructor
  · rintro ⟨⟨hu, _⟩, hp, hq⟩
    exact ⟨hu, hp, I.add_mem hq (half (h.adjoint_mem hp) hp)⟩
  · rintro ⟨hu, hp, hs⟩
    have hm := h.adjoint_mem hp
    refine ⟨⟨hu, ?_⟩, hp, ?_⟩
    · simpa only [mul_sub, mul_one, sub_add_cancel] using I.add_mem (h.weighted hm hu) hm
    · simpa only [add_sub_cancel_right] using I.sub_mem hs (half hm hp)

end Langlands.Global.WeilSiegel
