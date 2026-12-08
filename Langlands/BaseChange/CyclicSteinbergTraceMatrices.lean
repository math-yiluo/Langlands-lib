import Langlands.BaseChange.CyclicSteinbergParameters
import Langlands.BaseChange.CyclicSteinbergTraceReindex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul

/-!
# Specialized matrices in Waldspurger V.6

The right coefficients of the Weyl basis expansion determine matrices after
evaluation at the inducing tuple. The diagonal sum indexed by reversed
row-increasing permutations is invariant under the cyclic shift of its
column index.
-/

open scoped BigOperators

namespace Langlands.BaseChange

open CyclicSteinbergWeylSupport CyclicSteinbergParameters CyclicSteinbergTraceReindex

namespace CyclicSteinbergTraceMatrices

section CoefficientMatrices

variable {W A : Type*} [Group W] [MulAction W A]

/-- Matrix obtained from right coefficients `c` in the Weyl basis. -/
def coefficientMatrix (ev : A → ℂ) (c : W → A) : Matrix W W ℂ :=
  fun p t => ev (t⁻¹ • c (p * t⁻¹))

/-- Matrix for a constant right coefficient on the Weyl subgroup of the Levi. -/
noncomputable def parahoricMatrix (L : Subgroup W) (ev : A → ℂ) (x : A) : Matrix W W ℂ :=
  open Classical in
  fun p t => if p * t⁻¹ ∈ L then ev (t⁻¹ • x) else 0

variable [Fintype W] (L : Subgroup W) [Fintype L]

theorem mul_parahoricMatrix_apply (ev : A → ℂ) (x : A) (c : W → A) (p t : W) :
    (coefficientMatrix ev c * parahoricMatrix L ev x) p t =
      ∑ z : L, ev (t⁻¹ • x) * ev (((z : W) * t)⁻¹ • c (p * ((z : W) * t)⁻¹)) := by
  classical
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : W, if z ∈ L then
          ev (t⁻¹ • x) * ev ((z * t)⁻¹ • c (p * (z * t)⁻¹)) else 0 := by
      refine (Equiv.sum_comp (Equiv.mulRight t) _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro z _
      simp only [Equiv.coe_mulRight, coefficientMatrix, parahoricMatrix, mul_inv_cancel_right]
      split <;> simp [mul_comm]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

theorem mul_parahoricMatrix_diagonal (ev : A → ℂ) (x : A) (c : W → A) (w : L) (u a : W)
    (ha : u * a * u⁻¹ ∈ L)
    (hx : ev (((w : W) * u * a)⁻¹ • x) = ev (((w : W) * u)⁻¹ • x)) :
    (coefficientMatrix ev c * parahoricMatrix L ev x) ((w : W) * u) ((w : W) * u * a) =
      ∑ y : L, ev (((w : W) * u)⁻¹ • x) * ev ((((w : W) * u)⁻¹ * (y : W)) • c y) := by
  classical
  rw [← diagonalCoefficient_eq_sum_subgroup L w u a ev x c ha hx, mul_parahoricMatrix_apply,
    diagonalCoefficient]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← eq_mul_inv_iff_mul_eq, Fintype.sum_ite_eq', mul_assoc]

end CoefficientMatrices

section Specialization

open Classical

/-- The permutation acts on a coefficient by permuting its variables. -/
local instance variableAction {ι : Type*} : MulAction (Equiv.Perm ι) ((ι → ℂ) → ℂ) where
  smul p f := fun x => f (x ∘ p)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {r m : ℕ}

/-- The row-increasing permutations indexing the Steinberg diagonal sum before row reversal. -/
noncomputable def rowIncreasing (r m : ℕ) : Finset (Equiv.Perm (Fin (r * m))) :=
  Finset.univ.filter fun w => ∀ h : Fin r, StrictMono fun k : Fin m => w (finProdFinEquiv (h, k))

/-- The diagonal sum of the specialized matrix with its column shifted on the right by `a`. -/
noncomputable def steinbergDiagonalSum (normalization : ℂ) (q scale : ℝ) (ζ : ℂ)
    (c : Equiv.Perm (Fin (r * m)) → (Fin (r * m) → ℂ) → ℂ)
    (a : Equiv.Perm (Fin (r * m))) : ℂ :=
  let ev : ((Fin (r * m) → ℂ) → ℂ) → ℂ := fun f => f (parameter q scale ζ)
  let M := coefficientMatrix ev c *
    parahoricMatrix (columnWeylSubgroup r m) ev (parahoricCoefficient normalization q)
  ∑ w ∈ rowIncreasing r m, M (w * reverseRows r m) (w * reverseRows r m * a)

theorem steinbergDiagonalSum_eq_sum_subgroup {b : ℕ} (normalization : ℂ) (q scale : ℝ) (ζ : ℂ)
    (c : Equiv.Perm (Fin (r * (b + 1))) → (Fin (r * (b + 1)) → ℂ) → ℂ)
    (a : Equiv.Perm (Fin r))
    (hx : ∀ p : Equiv.Perm (Fin (r * (b + 1))),
      parahoricCoefficient normalization q
          (fun i => parameter q scale ζ ((p * permuteRows (b + 1) a)⁻¹ i)) =
        parahoricCoefficient normalization q (fun i => parameter q scale ζ (p⁻¹ i))) :
    steinbergDiagonalSum normalization q scale ζ c (permuteRows (b + 1) a) =
      ∑ w : columnWeylSubgroup r (b + 1), ∑ y : columnWeylSubgroup r (b + 1),
        let t := w.val * interleaveRows r (b + 1)
        parahoricCoefficient normalization q (fun i => parameter q scale ζ (t⁻¹ i)) *
          c y (fun i => parameter q scale ζ ((t⁻¹ * y.val) i)) := by
  classical
  let W := Equiv.Perm (Fin (r * (b + 1)))
  let L := columnWeylSubgroup r (b + 1)
  let u := interleaveRows r (b + 1)
  let v := reverseRows r (b + 1)
  let ev : ((Fin (r * (b + 1)) → ℂ) → ℂ) → ℂ := fun f => f (parameter q scale ζ)
  let x := parahoricCoefficient (r := r) (m := b + 1) normalization q
  let M := coefficientMatrix ev c * parahoricMatrix L ev x
  let f : W → ℂ := fun w => M (w * v) (w * v * permuteRows (b + 1) a)
  let e : L ↪ W :=
    ⟨fun l => (l : W) * u * v⁻¹,
      fun _ _ he => Subtype.ext (mul_right_cancel (mul_right_cancel he))⟩
  have he (l : L) (w : W) : e l = w ↔ w * v = (l : W) * u :=
    eq_comm.trans eq_mul_inv_iff_mul_eq
  have hmem (w : W) : w ∈ (Finset.univ : Finset L).map e ↔
      w ∈ rowIncreasing r (b + 1) ∧ ∀ h : Fin r, Function.Injective (imageColumn w h) := by
    rw [rowIncreasing]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, he]
    rw [rowIncreasing_no_repeatedColumn_iff]
    exact ⟨fun ⟨l, hl⟩ => ⟨l, l.property, hl⟩, fun ⟨l, hL, hl⟩ => ⟨⟨l, hL⟩, hl⟩⟩
  change ∑ w ∈ rowIncreasing r (b + 1), f w = _
  rw [← Finset.sum_subset (fun w hw => ((hmem w).mp hw).1) (f := f)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro w _
    have hw := (he w (e w)).mp rfl
    change M (e w * v) ((e w * v) * permuteRows (b + 1) a) = _
    rw [hw]
    exact mul_parahoricMatrix_diagonal L ev x c w u (permuteRows (b + 1) a)
      (interleaveRows_conj_permuteRows_mem a) (hx ((w : W) * u))
  · intro w hw hnot
    have hr : ∃ h : Fin r, ¬Function.Injective (imageColumn w h) := by
      by_contra hn
      exact hnot ((hmem w).mpr ⟨hw, fun h => by
        by_contra hbad
        exact hn ⟨h, hbad⟩⟩)
    obtain ⟨h, hh⟩ := hr
    have hw' := ((Finset.mem_filter.mp hw).2) h
    have hz : ev ((w * v * permuteRows (b + 1) a)⁻¹ • x) = 0 :=
      parahoricCoefficient_eq_zero_of_collision normalization q scale ζ w a h hw' hh
    change M (w * v) (w * v * permuteRows (b + 1) a) = 0
    simp only [M, mul_parahoricMatrix_apply, hz, zero_mul, Finset.sum_const_zero]

/-- At the V.5 tuple the cyclically shifted and ordinary diagonal sums agree. -/
theorem steinbergDiagonalSum_rowRotation {b : ℕ} (normalization : ℂ) (q scale : ℝ) {ζ : ℂ}
    (hr : r ≠ 0) (hζ : ζ ^ r = 1)
    (c : Equiv.Perm (Fin (r * (b + 1))) → (Fin (r * (b + 1)) → ℂ) → ℂ) :
    steinbergDiagonalSum normalization q scale ζ c (rowRotation r (b + 1)) =
      steinbergDiagonalSum normalization q scale ζ c 1 := by
  have hrotate : permuteRows (b + 1) (finRotate r).symm = rowRotation r (b + 1) := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    apply (permuteRows (b + 1) (finRotate r)).injective
    simp only [permuteRows_apply, rowRotation, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hone : permuteRows (b + 1) (1 : Equiv.Perm (Fin r)) = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [permuteRows_apply, Equiv.Perm.one_apply]
  rw [← hrotate, ← hone, steinbergDiagonalSum_eq_sum_subgroup, steinbergDiagonalSum_eq_sum_subgroup]
  · intro p
    rw [hone, mul_one]
  · intro p
    rw [hrotate]
    exact parahoricCoefficient_rowRotation normalization q scale hr hζ p

end Specialization

end CyclicSteinbergTraceMatrices

open CyclicSteinbergTraceMatrices

/-- The equality of the finite diagonal sums in V.6 for the shifted and unshifted matrices. -/
def CyclicSteinbergTraceMatricesStatement : Prop :=
  ∀ (r b : ℕ) (normalization : ℂ) (q scale : ℝ) (ζ : ℂ)
    (c : Equiv.Perm (Fin (r * (b + 1))) → (Fin (r * (b + 1)) → ℂ) → ℂ),
    r ≠ 0 → ζ ^ r = 1 →
    steinbergDiagonalSum normalization q scale ζ c (rowRotation r (b + 1)) =
      steinbergDiagonalSum normalization q scale ζ c 1

theorem cyclicSteinbergTraceMatrices : CyclicSteinbergTraceMatricesStatement :=
  fun _ _ normalization q scale _ c hr hζ => steinbergDiagonalSum_rowRotation
    normalization q scale hr hζ c

end Langlands.BaseChange
