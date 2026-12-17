import Langlands.AlgebraicGeometry.NormalizationDefect.Algebra
import Mathlib.GroupTheory.SemidirectProduct

/-! # Fixed vectors of a representation induced along the outer factor -/

noncomputable section
open TensorProduct

namespace Langlands.AlgebraicGeometry.Defect

variable {W D : Type*} [Group W] [Group D] {φ : D →* MulAut W}

lemma mul_inr_eq (g : W ⋊[φ] D) (d : D) :
    g * SemidirectProduct.inr d = SemidirectProduct.inr (g.right * d) *
      SemidirectProduct.inl ((SemidirectProduct.inr (g.right * d))⁻¹ * (g * SemidirectProduct.inr d)).left := by
  set e := (SemidirectProduct.inr (g.right * d) : W ⋊[φ] D)⁻¹ * (g * SemidirectProduct.inr d)
  have he : e.right = 1 := by simp [e]
  have h : SemidirectProduct.inl e.left = e := by
    rw [← SemidirectProduct.inl_left_mul_inr_right e, he]
    simp
  rw [h]
  exact (mul_inv_cancel_left _ _).symm

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The fixed vectors of the normal factor `W`. -/
abbrev fixedW (a : W ⋊[φ] D → V →ₗ[R] V) : Submodule R V :=
  fixed (fun w : W => a (SemidirectProduct.inl w))

section Act

variable {a : W ⋊[φ] D → V →ₗ[R] V}

lemma act_of_mem_fixedW (ha : ∀ g h x, a (g * h) x = a g (a h x)) {x : V} (hx : x ∈ fixedW a)
    (g : W ⋊[φ] D) (d : D) :
    a (g * SemidirectProduct.inr d) x = a (SemidirectProduct.inr (g.right * d)) x := by
  rw [mul_inr_eq, ha, (mem_fixed _ x).mp hx]

lemma one_of_mem_fixedW {x : V} (hx : x ∈ fixedW a) : a 1 x = x := by
  have := (mem_fixed _ x).mp hx 1
  simpa using this

lemma inr_mem_fixedW (ha : ∀ g h x, a (g * h) x = a g (a h x)) {x : V} (hx : x ∈ fixedW a)
    (d : D) : a (SemidirectProduct.inr d) x ∈ fixedW a := by
  rw [fixedW, mem_fixed]
  intro w
  rw [← ha, act_of_mem_fixedW ha hx, SemidirectProduct.right_inl, one_mul]

lemma mem_fixedW_of_mem_fixed {x : V} (hx : x ∈ fixed a) : x ∈ fixedW a := by
  rw [fixedW, mem_fixed]
  exact fun w => (mem_fixed a x).mp hx _

lemma sum_mem_fixed [Fintype D] (ha : ∀ g h x, a (g * h) x = a g (a h x)) {x : V}
    (hx : x ∈ fixedW a) : ∑ d, a (SemidirectProduct.inr d) x ∈ fixed a := by
  rw [mem_fixed]
  intro g
  rw [map_sum]
  simp_rw [← ha, act_of_mem_fixedW ha hx]
  exact Equiv.sum_comp (Equiv.mulLeft g.right) (fun d => a (SemidirectProduct.inr d) x)

end Act

/-- A decomposition of a representation `a` of `W ⋊ D` into pieces indexed by `D`: commuting
projections summing to the identity, which the action permutes through the projection to `D`.
A representation with such a decomposition is induced from the piece at `1`. -/
structure Splitting [Fintype D] (a : W ⋊[φ] D → V →ₗ[R] V) where
  piece : D → V →ₗ[R] V
  sum_eq : ∑ i, piece i = LinearMap.id
  orth : ∀ i j, i ≠ j → piece i ∘ₗ piece j = 0
  comm : ∀ g i, a g ∘ₗ piece i = piece (g.right * i) ∘ₗ a g

namespace Splitting

variable [Fintype D] {a : W ⋊[φ] D → V →ₗ[R] V} (S : Splitting a)

lemma sum_apply (x : V) : ∑ i, S.piece i x = x := by
  simpa using LinearMap.congr_fun S.sum_eq x

lemma orth_apply {i j : D} (h : i ≠ j) (x : V) : S.piece i (S.piece j x) = 0 := by
  simpa using LinearMap.congr_fun (S.orth i j h) x

lemma piece_piece (i : D) (x : V) : S.piece i (S.piece i x) = S.piece i x := by
  classical
  conv_rhs => rw [← S.sum_apply x, map_sum]
  rw [Finset.sum_eq_single i (fun j _ hj => S.orth_apply (Ne.symm hj) x) (by simp)]

lemma comm_apply (g : W ⋊[φ] D) (i : D) (x : V) :
    a g (S.piece i x) = S.piece (g.right * i) (a g x) := by
  simpa using LinearMap.congr_fun (S.comm g i) x

/-- The vectors fixed by `W` that lie in the piece at `1`. -/
def core : Submodule R V := fixedW a ⊓ LinearMap.ker (S.piece 1 - LinearMap.id)

lemma mem_core {x : V} : x ∈ S.core ↔ x ∈ fixedW a ∧ S.piece 1 x = x := by
  simp [core, sub_eq_zero]

lemma piece_mem_fixedW {x : V} (hx : x ∈ fixedW a) (i : D) : S.piece i x ∈ fixedW a := by
  rw [fixedW, mem_fixed] at hx ⊢
  intro w
  rw [S.comm_apply, SemidirectProduct.right_inl, one_mul, hx]

variable (ha : ∀ g h x, a (g * h) x = a g (a h x))
include ha

/-- The fixed vectors of `W ⋊ D` are identified with the core. -/
def fixedEquiv : fixed a ≃ₗ[R] S.core where
  toFun x := ⟨S.piece 1 x, (S.mem_core).mpr
    ⟨S.piece_mem_fixedW (mem_fixedW_of_mem_fixed x.2) 1, S.piece_piece 1 x⟩⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  invFun u := ⟨∑ d, a (SemidirectProduct.inr d) u, sum_mem_fixed ha ((S.mem_core).mp u.2).1⟩
  left_inv x := by
    ext
    simp only
    conv_rhs => rw [← S.sum_apply x]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [S.comm_apply, SemidirectProduct.right_inr, mul_one, (mem_fixed a _).mp x.2]
  right_inv u := by
    ext
    obtain ⟨hu, hu1⟩ := (S.mem_core).mp u.2
    simp only
    rw [map_sum, Finset.sum_eq_single (1 : D)]
    · rw [map_one, one_of_mem_fixedW hu, hu1]
    · intro d _ hd
      rw [← hu1, S.comm_apply, SemidirectProduct.right_inr, mul_one, S.orth_apply (Ne.symm hd)]
    · simp

/-- The fixed vectors of `W` are identified with functions from `D` to the core. -/
def fixedWEquiv : fixedW a ≃ₗ[R] (D → S.core) where
  toFun x d := ⟨a (SemidirectProduct.inr d⁻¹) (S.piece d x), (S.mem_core).mpr
    ⟨inr_mem_fixedW ha (S.piece_mem_fixedW x.2 d) _, by
      rw [S.comm_apply, SemidirectProduct.right_inr, inv_mul_cancel, S.piece_piece]⟩⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  invFun f := ⟨∑ d, a (SemidirectProduct.inr d) (f d), by
    refine Submodule.sum_mem _ fun d _ => inr_mem_fixedW ha ((S.mem_core).mp (f d).2).1 d⟩
  left_inv x := by
    ext
    simp only
    conv_rhs => rw [← S.sum_apply x]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha, ← SemidirectProduct.inr.map_mul, mul_inv_cancel, SemidirectProduct.inr.map_one,
      one_of_mem_fixedW (S.piece_mem_fixedW x.2 d)]
  right_inv f := by
    funext d
    ext
    simp only
    have hf (e : D) : a (SemidirectProduct.inr e) (f e) =
        S.piece e (a (SemidirectProduct.inr e) (f e)) := by
      conv_lhs => rw [← ((S.mem_core).mp (f e).2).2]
      rw [S.comm_apply, SemidirectProduct.right_inr, mul_one]
    rw [map_sum, Finset.sum_eq_single d]
    · rw [← hf, ← ha, ← SemidirectProduct.inr.map_mul, inv_mul_cancel,
        SemidirectProduct.inr.map_one, one_of_mem_fixedW ((S.mem_core).mp (f d).2).1]
    · intro e _ he
      rw [hf e, S.orth_apply (Ne.symm he)]
    · simp

/-- A splitting of a representation induces a splitting of its diagonal tensor product with a
dual lattice, piece by piece on the second factor. -/
def diagonal {L : Type*} [AddCommGroup L] (κ : W ⋊[φ] D →* (L ≃ₗ[ℤ] L)) :
    Splitting (R := R) (V := Module.Dual R (R ⊗[ℤ] L) ⊗[R] V) (diagonal κ a) where
  piece i := LinearMap.lTensor _ (S.piece i)
  sum_eq := by
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.lTensor_tmul, LinearMap.id_apply]
    rw [← TensorProduct.tmul_sum, S.sum_apply]
  orth i j h := by
    rw [← LinearMap.lTensor_comp, S.orth i j h, LinearMap.lTensor_zero]
  comm g i := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [Defect.diagonal, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, S.comm_apply]

end Splitting

/-- For a representation of `W ⋊ D` over a field whose restriction to the outer factor is
induced, the fixed vectors of `W` have `|D|` times the dimension of the fixed vectors of
`W ⋊ D`. -/
theorem finrank_fixedW_eq {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype D] {a : W ⋊[φ] D → V →ₗ[K] V}
    (ha : ∀ g h x, a (g * h) x = a g (a h x)) (S : Splitting a) :
    Module.finrank K (fixed (fun w : W => a (SemidirectProduct.inl w))) =
      Fintype.card D * Module.finrank K (fixed a) := by
  rw [(S.fixedWEquiv ha).finrank_eq, (S.fixedEquiv ha).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Langlands.AlgebraicGeometry.Defect
