import Langlands.Endoscopy.Real.RealEllipticEmbeddingStatement

/-! # Rigidity of marked rotations on signed real planes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} (A : Planes m ≃ₗ[ℝ] Planes m)
  (hA : ∀ (u : CompactElliptic m) (x : Planes m) (i : Half m),
    A (rotation u x) i = (u i : ℂ) * A x i)

include hA in
/-- The half-turn in plane `i` fixes precisely the vectors vanishing there. -/
private theorem coordinate_eq (x y : Planes m) (i : Half m) (h : x i = y i) :
    A x i = A y i := by
  have fixed : rotation (Pi.mulSingle i (-1)) (x - y) = x - y := by
    funext j
    change ((Pi.mulSingle i (-1) : CompactElliptic m) j : ℂ) * (x - y) j = (x - y) j
    by_cases hj : j = i
    · simp [hj, h]
    · rw [Pi.mulSingle_eq_of_ne hj, Circle.coe_one, one_mul]
  have he := hA (Pi.mulSingle i (-1)) (x - y) i
  rw [fixed, Pi.mulSingle_eq_same, Circle.coe_neg, Circle.coe_one, neg_one_mul,
    CharZero.eq_neg_self_iff, map_sub, Pi.sub_apply, sub_eq_zero] at he
  exact he

include hA in
/-- Compare with a real linear combination of the all-ones vector and its quarter-turn. -/
private theorem diagonal_apply (x : Planes m) (i : Half m) :
    A x i = A 1 i * x i := by
  let q : CompactElliptic m := fun _ => ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hq : (q i : ℂ) = Complex.I := rfl
  let y := (x i).re • (1 : Planes m) + (x i).im • rotation q 1
  have hy : x i = y i := by
    change x i = (x i).re • (1 : ℂ) + (x i).im • ((q i : ℂ) * 1)
    rw [hq, mul_one, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [coordinate_eq A hA x y i hy]
  dsimp only [y]
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hA, hq,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im, mul_comm]

private theorem signed_single (s : PairSigns m) (i : Half m) (z : ℂ) :
    signed s (Pi.single i z) (Pi.single i z) = 2 * ((s i : ℤ) : ℝ) * ‖z‖ ^ 2 := by
  rw [signed, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem sign_and_norm (a b : ℤˣ) (z : ℂ)
    (h : 2 * ((b : ℤ) : ℝ) * ‖z‖ ^ 2 = 2 * ((a : ℤ) : ℝ)) : a = b ∧ ‖z‖ = 1 := by
  have hn : ‖z‖ ≠ -1 := by linarith [norm_nonneg z]
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    norm_num [hn] at h ⊢ <;> linarith [sq_nonneg ‖z‖]

end EllipticPlanes

/-- An isometry intertwining the marked rotations preserves each plane sign and
acts between the two charts by a unique tuple of unit complex multipliers. -/
theorem realEllipticEmbedding : RealEllipticEmbeddingStatement := by
  intro m d s t e f g hg
  let A := e.coord.symm.trans (g.val.trans f.coord)
  have hA (u : CompactElliptic m) (x : Planes m) (i : Half m) :
      A (rotation u x) i = (u i : ℂ) * A x i := by
    have he := congrArg (fun k : full m d => f.coord (k.val (e.coord.symm x)) i) (hg u)
    change f.coord (g.val (e.coord.symm (rotation u (e.coord (e.coord.symm x))))) i =
      f.coord ((f.rotate u).val (g.val (e.coord.symm x))) i at he
    rw [e.coord.apply_symm_apply, f.rotate_apply] at he
    exact he
  have isom (x : Planes m) : signed t (A x) (A x) = signed s x x := by
    change signed t (f.coord (g.val (e.coord.symm x))) (f.coord (g.val (e.coord.symm x))) = _
    rw [f.isometry]
    refine (g.property _ _).trans ?_
    change pairing m d (e.coord.symm x) (e.coord.symm x) = _
    rw [← e.isometry, e.coord.apply_symm_apply]
  have hs (i : Half m) : s i = t i ∧ ‖A 1 i‖ = 1 := by
    have hi : A (Pi.single i 1) = Pi.single i (A 1 i) := by
      funext j
      rw [diagonal_apply A hA]
      by_cases hji : j = i
      · simp [hji]
      · simp [Pi.single_eq_of_ne hji]
    have h := isom (Pi.single i 1)
    rw [hi, signed_single, signed_single, norm_one, one_pow, mul_one] at h
    exact sign_and_norm _ _ _ h
  refine ⟨funext (fun i => (hs i).1),
    fun i => ⟨A 1 i, mem_sphere_zero_iff_norm.mpr (hs i).2⟩, ?_, ?_⟩
  · intro x i
    have he := diagonal_apply A hA (e.coord x) i
    change f.coord (g.val (e.coord.symm (e.coord x))) i = A 1 i * e.coord x i at he
    rw [e.coord.symm_apply_apply] at he
    exact he
  · intro u hu
    funext i
    apply Circle.ext
    have he := hu (e.coord.symm 1) i
    rw [e.coord.apply_symm_apply, Pi.one_apply, mul_one] at he
    exact he.symm

end Langlands.Endoscopy.Real
