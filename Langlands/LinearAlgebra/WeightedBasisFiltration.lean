import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Basic.Real.Basic

/-!
# Filtrations and block-diagonal parts for a basis with real weights

Let `b` be a finite basis of a vector space `V` and `w : ι → ℝ` a weight for each basis vector.
This module studies the endomorphisms of `V` that do not lower the weight ("upper"
endomorphisms) and their block-diagonal parts.

* `supp b p`: the span of the basis vectors `b i` with `p i`, described by coordinates;
* `proj b p`: the projection onto `supp b p` along the other basis vectors;
* `IsUpper b w T`: `T (b j)` only has components of weight `≥ w j`;
* `gr b w T`: the block-diagonal part of `T`, keeping the components between basis vectors of
  equal weight.

For upper endomorphisms, `gr` is multiplicative (`gr_mul`), upper units have upper inverses
(`IsUpper.inv`), and `T` and `gr T` have the same determinant (`IsUpper.det_gr`). Lower
endomorphisms are the upper endomorphisms for the weights `-w`, with the same block-diagonal
part (`gr_neg`).
-/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.LinearAlgebra.WeightedBasis

open scoped Classical

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  (b : Basis ι K V) (w : ι → ℝ)

/-! ## Coordinate subspaces and projections -/

/-- The span of the basis vectors `b i` with `p i`: the vectors whose `i`-th coordinate
vanishes whenever `p i` fails. -/
def supp (p : ι → Prop) : Submodule K V where
  carrier := {x | ∀ i, ¬ p i → b.repr x i = 0}
  add_mem' {x y} hx hy i hi := by
    rw [map_add, Finsupp.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' i _ := by rw [map_zero, Finsupp.zero_apply]
  smul_mem' r x hx i hi := by
    rw [map_smul, Finsupp.smul_apply, hx i hi, smul_zero]

omit [Fintype ι] in
variable {b} in
theorem mem_supp {p : ι → Prop} {x : V} : x ∈ supp b p ↔ ∀ i, ¬ p i → b.repr x i = 0 :=
  Iff.rfl

omit [Fintype ι] in
theorem basis_mem_supp {p : ι → Prop} {j : ι} (hj : p j) : b j ∈ supp b p := by
  intro i hi
  rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right]
  rintro rfl
  exact hi hj

omit [Fintype ι] in
theorem supp_mono {p q : ι → Prop} (h : ∀ i, p i → q i) : supp b p ≤ supp b q :=
  fun _ hx i hi => hx i fun hp => hi (h i hp)

/-- A linear map sends `supp b p` into a submodule `S` as soon as it sends the basis vectors
`b j`, `p j`, into `S`. -/
theorem map_mem_of_basis {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    {p : ι → Prop} {S : Submodule K W} (hf : ∀ j, p j → f (b j) ∈ S) {x : V}
    (hx : x ∈ supp b p) : f x ∈ S := by
  rw [← b.sum_repr x, map_sum]
  refine S.sum_mem fun j _ => ?_
  rw [map_smul]
  by_cases hj : p j
  · exact S.smul_mem _ (hf j hj)
  · rw [hx j hj, zero_smul]
    exact S.zero_mem

/-- Two linear maps agreeing on the basis vectors `b j` with `p j` agree on `supp b p`. -/
theorem eq_of_basis {W : Type*} [AddCommGroup W] [Module K W] {f g : V →ₗ[K] W}
    {p : ι → Prop} (hfg : ∀ j, p j → f (b j) = g (b j)) {x : V} (hx : x ∈ supp b p) :
    f x = g x := by
  have := map_mem_of_basis b (f - g) (S := ⊥) (fun j hj => by
    rw [LinearMap.sub_apply, hfg j hj, sub_self]; exact Submodule.zero_mem _) hx
  rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at this

/-- The rank-one endomorphism `x ↦ (b.repr x k) • b k`. -/
def coordEnd (k : ι) : Module.End K V :=
  (b.coord k).smulRight (b k)

omit [Fintype ι] in
theorem coordEnd_apply (k : ι) (x : V) : coordEnd b k x = b.repr x k • b k :=
  rfl

/-- The projection onto `supp b p` along the basis vectors `b i` with `¬ p i`. -/
def proj (p : ι → Prop) : Module.End K V :=
  ∑ k ∈ Finset.univ.filter p, coordEnd b k

theorem proj_apply (p : ι → Prop) (x : V) :
    proj b p x = ∑ k ∈ Finset.univ.filter p, b.repr x k • b k := by
  simp only [proj, LinearMap.sum_apply, coordEnd_apply]

theorem repr_proj (p : ι → Prop) (x : V) (i : ι) :
    b.repr (proj b p x) i = if p i then b.repr x i else 0 := by
  rw [proj_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.univ.filter p) i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem proj_congr {p q : ι → Prop} (h : ∀ i, p i ↔ q i) : proj b p = proj b q := by
  have : p = q := funext fun i => propext (h i)
  rw [this]

theorem proj_basis (p : ι → Prop) (j : ι) : proj b p (b j) = if p j then b j else 0 := by
  apply b.repr.injective
  ext i
  rw [repr_proj]
  by_cases hj : p j
  · rw [ite_eq_left hj]
    split_ifs with hi
    · rfl
    · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h : j = i => hi (h ▸ hj))]
  · rw [ite_eq_right hj, map_zero, Finsupp.zero_apply]
    split_ifs with hi
    · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h : j = i => hj (h ▸ hi))]
    · rfl

theorem proj_mem_supp (p : ι → Prop) (x : V) : proj b p x ∈ supp b p := by
  intro i hi
  rw [repr_proj, ite_eq_right hi]

theorem proj_eq_self {p : ι → Prop} {x : V} (hx : x ∈ supp b p) : proj b p x = x := by
  apply b.repr.injective
  ext i
  rw [repr_proj]
  split_ifs with h
  · rfl
  · rw [hx i h]

theorem proj_eq_zero {p q : ι → Prop} (hpq : ∀ i, q i → ¬ p i) {x : V} (hx : x ∈ supp b q) :
    proj b p x = 0 := by
  apply b.repr.injective
  ext i
  rw [repr_proj, map_zero, Finsupp.zero_apply]
  split_ifs with h
  · exact hx i fun hq => hpq i hq h
  · rfl

theorem proj_add_proj_not (p : ι → Prop) : proj b p + proj b (fun i => ¬ p i) = 1 := by
  apply LinearMap.ext
  intro x
  apply b.repr.injective
  ext i
  rw [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_proj, repr_proj]
  split_ifs <;> simp_all

theorem proj_mul_proj (p q : ι → Prop) : proj b p * proj b q = proj b (fun i => p i ∧ q i) := by
  apply LinearMap.ext
  intro x
  apply b.repr.injective
  ext i
  rw [Module.End.mul_apply, repr_proj, repr_proj, repr_proj]
  split_ifs <;> simp_all

theorem proj_idem (p : ι → Prop) : proj b p * proj b p = proj b p := by
  rw [proj_mul_proj]
  exact proj_congr b fun i => and_self_iff

/-! ## Weight filtrations -/

/-- The vectors of weight `≥ c`. -/
abbrev Fge (c : ℝ) : Submodule K V := supp b fun i => c ≤ w i

/-- The vectors of weight `> c`. -/
abbrev Fgt (c : ℝ) : Submodule K V := supp b fun i => c < w i

/-- The vectors of weight exactly `c`. -/
abbrev Wt (c : ℝ) : Submodule K V := supp b fun i => w i = c

/-- The projection onto the vectors of weight `c`. -/
abbrev projEq (c : ℝ) : Module.End K V := proj b fun i => w i = c

/-- An endomorphism is **upper** if it does not lower weights: `T (b j)` has weight `≥ w j`. -/
def IsUpper (T : Module.End K V) : Prop :=
  ∀ j, T (b j) ∈ Fge b w (w j)

/-- The block-diagonal part of `T`: `gr T (b j)` is the weight-`w j` component of `T (b j)`. -/
def gr (T : Module.End K V) : Module.End K V :=
  ∑ k, coordEnd b k * T * proj b (fun j => w j = w k)

theorem gr_basis (T : Module.End K V) (j : ι) : gr b w T (b j) = projEq b w (w j) (T (b j)) := by
  simp only [gr, LinearMap.sum_apply, Module.End.mul_apply, proj_basis]
  rw [proj_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => w j = w k)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun k => ¬ w j = w k) (fun k hk => by
    rw [Finset.mem_filter] at hk
    rw [ite_eq_right hk.2, map_zero, map_zero]), add_zero]
  refine Finset.sum_congr ?_ fun k hk => ?_
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm
  · rw [Finset.mem_filter] at hk
    rw [ite_eq_left hk.2.symm, coordEnd_apply]

theorem gr_neg (T : Module.End K V) : gr b (-w) T = gr b w T := by
  simp only [gr, Pi.neg_apply, neg_inj]

omit [Fintype ι] in
theorem isUpper_neg_iff (T : Module.End K V) :
    IsUpper b (-w) T ↔ ∀ j, T (b j) ∈ supp b fun i => w i ≤ w j := by
  simp only [IsUpper, Fge, Pi.neg_apply, neg_le_neg_iff]

theorem gr_mem_wt (T : Module.End K V) {c : ℝ} {x : V} (hx : x ∈ Wt b w c) :
    gr b w T x ∈ Wt b w c :=
  map_mem_of_basis b (gr b w T) (fun j hj => by
    rw [gr_basis, hj]; exact proj_mem_supp b _ _) hx

theorem projEq_eq_zero {c : ℝ} {x : V} (hx : x ∈ Fgt b w c) : projEq b w c x = 0 :=
  proj_eq_zero b (fun _ hi h => (ne_of_lt hi) h.symm) hx

theorem projEq_eq_self {c : ℝ} {x : V} (hx : x ∈ Wt b w c) : projEq b w c x = x :=
  proj_eq_self b hx

variable {b w}

theorem IsUpper.mapsTo_fge {T : Module.End K V} (hT : IsUpper b w T) {c : ℝ} {x : V}
    (hx : x ∈ Fge b w c) : T x ∈ Fge b w c :=
  map_mem_of_basis b T (fun j hj => supp_mono b (fun _ hi => le_trans hj hi) (hT j)) hx

theorem IsUpper.mapsTo_fgt {T : Module.End K V} (hT : IsUpper b w T) {c : ℝ} {x : V}
    (hx : x ∈ Fgt b w c) : T x ∈ Fgt b w c :=
  map_mem_of_basis b T (fun j hj => supp_mono b (fun _ hi => lt_of_lt_of_le hj hi) (hT j)) hx

/-- For `x` of weight `c`, the weight-`c` component of `T x` is `gr T x`. -/
theorem projEq_apply (T : Module.End K V) {c : ℝ} {x : V}
    (hx : x ∈ Wt b w c) : projEq b w c (T x) = gr b w T x := by
  refine eq_of_basis b (f := projEq b w c ∘ₗ T) (g := gr b w T) (fun j hj => ?_) hx
  rw [LinearMap.comp_apply, gr_basis, hj]

/-- For an upper endomorphism `T` and `x` of weight `c`, `T x - gr T x` has weight `> c`. -/
theorem IsUpper.sub_gr_mem {T : Module.End K V} (hT : IsUpper b w T) {c : ℝ} {x : V}
    (hx : x ∈ Wt b w c) : T x - gr b w T x ∈ Fgt b w c := by
  refine map_mem_of_basis b (T - gr b w T) (fun j hj => ?_) hx
  rw [LinearMap.sub_apply, gr_basis, hj]
  intro i hi
  rw [map_sub, Finsupp.sub_apply, repr_proj]
  split_ifs with h
  · rw [sub_self]
  · rw [sub_zero]
    exact hT j i (fun hle => hi (lt_of_le_of_ne (hj ▸ hle) (fun he => h (hj ▸ he.symm))))

omit [Fintype ι] in
theorem isUpper_one : IsUpper b w 1 := fun _ => basis_mem_supp b (le_refl _)

theorem IsUpper.mul {S T : Module.End K V} (hS : IsUpper b w S) (hT : IsUpper b w T) :
    IsUpper b w (S * T) := fun j => hS.mapsTo_fge (hT j)

theorem gr_one : gr b w (1 : Module.End K V) = 1 := by
  apply b.ext
  intro j
  rw [gr_basis]
  simp only [Module.End.one_apply]
  exact projEq_eq_self b w (basis_mem_supp b rfl)

/-- `gr` is multiplicative on upper endomorphisms. -/
theorem gr_mul {S T : Module.End K V} (hS : IsUpper b w S) (hT : IsUpper b w T) :
    gr b w (S * T) = gr b w S * gr b w T := by
  apply b.ext
  intro j
  have hj : b j ∈ Wt b w (w j) := basis_mem_supp b rfl
  rw [gr_basis, Module.End.mul_apply, Module.End.mul_apply]
  have hsplit : T (b j) = gr b w T (b j) + (T (b j) - gr b w T (b j)) := by abel
  rw [hsplit, map_add, map_add, projEq_apply S (gr_mem_wt b w T hj),
    projEq_eq_zero b w (hS.mapsTo_fgt (hT.sub_gr_mem hj)), add_zero]

/-! ## Matrices, inverses and determinants -/

theorem isUpper_iff_blockTriangular (T : Module.End K V) :
    IsUpper b w T ↔ (LinearMap.toMatrix b b T).BlockTriangular (OrderDual.toDual ∘ w) := by
  constructor
  · intro hT i j hij
    rw [LinearMap.toMatrix_apply]
    exact hT j i (not_le.mpr hij)
  · intro hT j i hi
    have := hT (i := i) (j := j) (not_le.mp hi)
    rwa [LinearMap.toMatrix_apply] at this

/-- The inverse of an upper unit is upper. -/
theorem IsUpper.inv {T : (Module.End K V)ˣ} (hT : IsUpper b w (T : Module.End K V)) :
    IsUpper b w (↑T⁻¹ : Module.End K V) := by
  rw [isUpper_iff_blockTriangular] at hT ⊢
  have hinv : LinearMap.toMatrix b b (↑T⁻¹ : Module.End K V) =
      (LinearMap.toMatrix b b (T : Module.End K V))⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← LinearMap.toMatrix_mul, Units.inv_mul, LinearMap.toMatrix_one]
  have hu : IsUnit (LinearMap.toMatrix b b (T : Module.End K V)) :=
    (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom T).isUnit
  have : Invertible (LinearMap.toMatrix b b (T : Module.End K V)) := hu.invertible
  rw [hinv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hT

/-- An upper endomorphism and its block-diagonal part have the same determinant. -/
theorem IsUpper.det_gr {T : Module.End K V} (hT : IsUpper b w T) :
    LinearMap.det (gr b w T) = LinearMap.det T := by
  have hgr : IsUpper b w (gr b w T) := fun j => by
    rw [gr_basis]
    exact supp_mono b (fun i hi => le_of_eq hi.symm) (proj_mem_supp b _ _)
  have h1 : (LinearMap.toMatrix b b (gr b w T)).det = LinearMap.det (gr b w T) :=
    LinearMap.det_toMatrix b (gr b w T)
  have h2 : (LinearMap.toMatrix b b T).det = LinearMap.det T := LinearMap.det_toMatrix b T
  rw [← h1, ← h2, ((isUpper_iff_blockTriangular _).mp hgr).det,
    ((isUpper_iff_blockTriangular _).mp hT).det]
  refine Finset.prod_congr (by rfl) fun a _ => congrArg Matrix.det ?_
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply, LinearMap.toMatrix_apply, gr_basis,
    repr_proj]
  have : w ↑i = w ↑j := by
    have h1 := i.2
    have h2 := j.2
    simp only [Function.comp_apply] at h1 h2
    exact OrderDual.toDual.injective (h1.trans h2.symm)
  rw [ite_eq_left this]

end Langlands.LinearAlgebra.WeightedBasis
