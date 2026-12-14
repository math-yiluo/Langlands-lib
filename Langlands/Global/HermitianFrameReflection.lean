import Langlands.Global.HermitianTracePhase

/-! # Rank one transformations of Hermitian triples -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura

namespace Langlands.Global.WeilSiegel

variable {R D : Type*} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)

/-- The linear automorphisms preserving the full Hermitian pairing. -/
def frameUnitary : Subgroup (V ≃ₗ[R] V) where
  carrier := {g | ∀ x y, framePair σ a (g x) (g y) = framePair σ a x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by simpa using (hg (g.symm x) (g.symm y)).symm

theorem framePair_sub_left (x y z : V) :
    framePair σ a (x - y) z = framePair σ a x z - framePair σ a y z := by
  apply eq_sub_of_add_eq
  rw [← framePair_add_left, sub_add_cancel]

theorem framePair_sub_right (x y z : V) :
    framePair σ a x (y - z) = framePair σ a x y - framePair σ a x z := by
  apply eq_sub_of_add_eq
  rw [← framePair_add_right, sub_add_cancel]

/-- Subtract the multiple of `u` given by dividing the pairing on the left by `d`. -/
def frameReflection (u : V) (d : Dˣ) : V →ₗ[R] V where
  toFun x := x - frameRight ((↑d⁻¹ : D) * framePair σ a u x) u
  map_add' x y := by
    simp only [framePair_add_right, mul_add, frameRight]
    ext <;> simp <;> abel
  map_smul' r x := by
    simp [framePair, frameRight, ← smul_add, smul_sub]

variable (u : D × D × D) (d : Dˣ)

theorem framePair_frameReflection (hd : (d : D) + σ d = framePair σ a u u) (x : V) :
    framePair σ a u (frameReflection σ a u d x) =
      -(σ d * ((↑d⁻¹ : D) * framePair σ a u x)) := by
  change framePair σ a u (x - frameRight _ u) = _
  rw [framePair_sub_right, framePair_right_right, ← hd, add_mul, ← mul_assoc (d : D),
    d.mul_inv, one_mul]
  abel

theorem frameReflection_inverse (hd : (d : D) + σ d = framePair σ a u u) (x : V) :
    frameReflection σ a u (σ.units d) (frameReflection σ a u d x) = x := by
  change frameReflection σ a u d x - frameRight ((↑(σ.units d)⁻¹ : D) *
    framePair σ a u (frameReflection σ a u d x)) u = x
  rw [framePair_frameReflection σ a u d hd, mul_neg, ← σ.units_val, ← mul_assoc,
    Units.inv_mul, one_mul]
  ext <;> simp [frameReflection, frameRight]

theorem frameReflection_pair (ha : σ a = a) (hd : (d : D) + σ d = framePair σ a u u)
    (x y : V) : framePair σ a (frameReflection σ a u d x) (frameReflection σ a u d y) =
      framePair σ a x y := by
  change framePair σ a (x - frameRight ((↑d⁻¹ : D) * framePair σ a u x) u)
    (frameReflection σ a u d y) = _
  rw [framePair_sub_left, framePair_right_left, framePair_frameReflection σ a u d hd,
    σ.apply_mul, framePair_swap σ a ha, mul_neg, mul_assoc, ← mul_assoc (σ (↑d⁻¹ : D)),
    ← σ.apply_mul, d.mul_inv, σ.apply_one, one_mul]
  change framePair σ a x (y - frameRight _ u) - _ = _
  rw [framePair_sub_right, framePair_right_right, sub_neg_eq_add, sub_add_cancel]

/-- A rank one unitary transformation, with inverse given by the conjugate parameter. -/
def frameReflectionUnitary (ha : σ a = a) (hd : (d : D) + σ d = framePair σ a u u) :
    frameUnitary σ a :=
  ⟨{ frameReflection σ a u d with
      invFun := frameReflection σ a u (σ.units d)
      left_inv := frameReflection_inverse σ a u d hd
      right_inv := by
        intro x
        simpa using frameReflection_inverse σ a u (σ.units d) (by simpa [add_comm] using hd) x },
    frameReflection_pair σ a u d ha hd⟩

/-- When the pairing with the difference is a unit, one transformation suffices. -/
theorem exists_frameUnitary_of_pair_isUnit (ha : σ a = a) (x y : V)
    (he : framePair σ a x x = framePair σ a y y) (hu : IsUnit (framePair σ a (x-y) x)) :
    ∃ g : frameUnitary σ a, g.val x = y := by
  let d := hu.unit
  have hd : (d : D) + σ d = framePair σ a (x-y) (x-y) := by
    rw [show (d : D) = _ from hu.unit_spec, framePair_swap σ a ha, framePair_sub_right,
      framePair_sub_right, framePair_sub_left σ a x y y, he]
    abel
  refine ⟨frameReflectionUnitary σ a (x-y) d ha hd, ?_⟩
  change x - frameRight ((↑d⁻¹ : D) * framePair σ a (x-y) x) (x-y) = y
  rw [← show (d : D) = _ from hu.unit_spec, d.inv_mul, show frameRight 1 (x-y) = x-y by
    ext <;> simp [frameRight], sub_sub_cancel]

/-- Negating every coordinate preserves the Hermitian pairing. -/
def frameNeg : frameUnitary σ a :=
  ⟨LinearEquiv.neg R, by
    intro x y
    change framePair σ a (-x) (-y) = _
    simp [framePair]⟩

variable (hdiv : ∀ t : D, t ≠ 0 → IsUnit t)

include hdiv in
private theorem exists_frameUnitary_of_anisotropic [Algebra ℚ D] (ha : σ a = a) (x y : V)
    (he : framePair σ a x x = framePair σ a y y) (hx : framePair σ a x x ≠ 0) :
    ∃ g : frameUnitary σ a, g.val x = y := by
  by_cases hu : framePair σ a (x-y) x = 0
  · have hn : framePair σ a (x - -y) x ≠ 0 := by
      rw [framePair_sub_left, sub_eq_zero] at hu
      rw [sub_neg_eq_add, framePair_add_left, ← hu, ← two_smul ℚ]
      exact smul_ne_zero two_ne_zero hx
    have hny : framePair σ a (-y) (-y) = framePair σ a y y := (frameNeg σ a).property y y
    obtain ⟨g,hg⟩ := exists_frameUnitary_of_pair_isUnit σ a ha x (-y) (he.trans hny.symm) (hdiv _ hn)
    refine ⟨frameNeg σ a * g, ?_⟩
    change -g.val x = y
    rw [hg, neg_neg]
  exact exists_frameUnitary_of_pair_isUnit σ a ha x y he (hdiv _ hu)

include hdiv in
private theorem exists_frameUnitary_of_isotropic (ha : σ a = a) (ha' : IsUnit a) (x : V)
    (hx : x ≠ 0) (he : framePair σ a x x = 0) :
    ∃ g : frameUnitary σ a, g.val x = (0,1,0) := by
  by_cases hz : x.2.2 = 0
  · have hy : x.2.1 ≠ 0 := by
      intro hy
      have hx1 : x.1 ≠ 0 := fun h => hx (Prod.ext h (Prod.ext hy hz))
      have hs : σ x.1 ≠ 0 := fun h => hx1 (σ.involutive.injective (h.trans σ.apply_zero.symm))
      have hh := ((hdiv _ hs).mul ha').mul (hdiv _ hx1)
      simp [framePair, hz] at he
      have : Nontrivial D := ⟨⟨_,_,hx1⟩⟩
      exact hh.ne_zero he
    obtain ⟨g,hg⟩ := exists_frameUnitary_of_pair_isUnit σ a ha x (0,0,1)
      (he.trans (by simp [framePair])) (hdiv _ (by rw [framePair_sub_left, he]; simp [framePair, hy]))
    have : Nontrivial D := ⟨⟨_,_,hy⟩⟩
    obtain ⟨k,hk⟩ := exists_frameUnitary_of_pair_isUnit σ a ha (0,0,1) (0,1,0)
      (by simp [framePair]) (hdiv _ (by rw [framePair_sub_left]; simp [framePair]))
    exact ⟨k * g, (congrArg k.val hg).trans hk⟩
  exact exists_frameUnitary_of_pair_isUnit σ a ha x (0,1,0)
    (he.trans (by simp [framePair])) (hdiv _ (by rw [framePair_sub_left, he]; simp [framePair, hz]))

include hdiv in
/-- Over a division algebra of characteristic zero, the full unitary group acts
transitively on the nonzero triples of any given Hermitian value. -/
theorem exists_frameUnitary [Algebra ℚ D] (ha : σ a = a) (ha' : IsUnit a) (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : framePair σ a x x = framePair σ a y y) :
    ∃ g : frameUnitary σ a, g.val x = y := by
  by_cases h : framePair σ a x x = 0
  · obtain ⟨g,hg⟩ := exists_frameUnitary_of_isotropic σ a hdiv ha ha' x hx h
    obtain ⟨k,hk⟩ := exists_frameUnitary_of_isotropic σ a hdiv ha ha' y hy (he.symm.trans h)
    exact ⟨k⁻¹ * g, k.val.symm_apply_eq.mpr (hg.trans hk.symm)⟩
  exact exists_frameUnitary_of_anisotropic σ a hdiv ha x y he h

end Langlands.Global.WeilSiegel
