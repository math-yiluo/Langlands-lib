import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Pi

/-!
# Homogeneous cochains as functions

For a type `X` and an abelian group `M`, the functions `(Fin (n + 1) → X) → M` form the
homogeneous cochains of degree `n`, with the deletion differential
`(d F) x = ∑ i, (-1) ^ i • F (x ∘ Fin.succAbove i)`.
-/

universe u v

namespace Langlands.HomogeneousCochain

open CategoryTheory

variable {X : Type u} {M : Type v} [AddCommGroup M]

/-- The deletion differential on homogeneous cochains:
`(d n F) x = ∑ i : Fin (n + 2), (-1) ^ i • F (fun j => x (i.succAbove j))`. -/
def d (n : ℕ) : ((Fin (n + 1) → X) → M) →+ ((Fin (n + 2) → X) → M) where
  toFun F x := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F (fun j => x (i.succAbove j))
  map_zero' := by ext x; simp
  map_add' F F' := by ext x; simp [Finset.sum_add_distrib, smul_add]

theorem d_apply (n : ℕ) (F : (Fin (n + 1) → X) → M) (x : Fin (n + 2) → X) :
    d n F x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F (fun j => x (i.succAbove j)) :=
  rfl

variable (X M) in
/-- The cosimplicial abelian group `[n] ↦ ((Fin (n + 1) → X) → M)`, whose cofaces are
precomposition with the face maps. -/
def cosimplicial : CosimplicialObject AddCommGrpCat.{max u v} where
  obj n := AddCommGrpCat.of ((Fin (n.len + 1) → X) → M)
  map f := AddCommGrpCat.ofHom
    { toFun := fun F y => F (fun j => y (f.toOrderHom j))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem cosimplicial_objD (n : ℕ) (F : (Fin (n + 1) → X) → M) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial X M) n).hom F = d n F := by
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  rw [show (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (cosimplicial X M).δ i).hom =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((cosimplicial X M).δ i).hom from
    map_sum (AddCommGrpCat.homAddEquiv) _ _]
  change ((_ : (Fin (n + 2) → X) → M)) = _
  refine funext fun x => ?_
  have h1 := AddMonoidHom.finsetSum_apply
    (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) • ((cosimplicial X M).δ i).hom) Finset.univ F
  refine (congrFun h1 x).trans ((Finset.sum_apply x Finset.univ _).trans ?_)
  rw [d_apply]
  exact Finset.sum_congr rfl fun c _ => rfl

/-- The deletion differential squares to zero. -/
theorem d_d (n : ℕ) (F : (Fin (n + 1) → X) → M) : d (n + 1) (d n F) = 0 := by
  rw [← cosimplicial_objD, ← cosimplicial_objD]
  exact congrArg (fun φ => AddCommGrpCat.Hom.hom φ F)
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial X M) n)

/-- An additive map commutes with the deletion differential. -/
theorem d_comp {N : Type*} [AddCommGroup N] (φ : M →+ N) (n : ℕ) (F : (Fin (n + 1) → X) → M) :
    (fun x => φ (d n F x)) = d n (fun y => φ (F y)) := by
  funext x
  simp only [d_apply, map_sum, map_zsmul]

/-- The cochain `F` is unchanged when each argument is multiplied on the right by an element
of `K`. -/
def IsRightInvariant {π : Type*} [Mul π] (K : Set π) {m : ℕ} (F : (Fin m → π) → M) : Prop :=
  ∀ x y : Fin m → π, (∀ i, y i ∈ K) → F (fun i => x i * y i) = F x

/-- The cochain `F` is equivariant for the action `σ` of `π` on `M` and the diagonal action of
`π` by left multiplication on the arguments. -/
def IsEquivariant {π : Type*} [Mul π] (σ : π → M →+ M) {m : ℕ} (F : (Fin m → π) → M) : Prop :=
  ∀ (g : π) (x : Fin m → π), F (fun i => g * x i) = σ g (F x)

theorem isRightInvariant_d {π : Type*} [Mul π] {K : Set π} {n : ℕ} {F : (Fin (n + 1) → π) → M}
    (hF : IsRightInvariant K F) : IsRightInvariant K (d n F) := by
  intro x y hy
  simp only [d_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hF (fun j => x (i.succAbove j)) (fun j => y (i.succAbove j)) fun j => hy _]

theorem isEquivariant_d {π : Type*} [Mul π] {σ : π → M →+ M} {n : ℕ}
    {F : (Fin (n + 1) → π) → M} (hF : IsEquivariant σ F) : IsEquivariant σ (d n F) := by
  intro g x
  simp only [d_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hF]

/-- The cone construction: `cone c a F x = ∑ k, c k * F (Fin.cons (a k) x)`. When
`∑ k, c k = 1` it is a contracting homotopy for the deletion differential. -/
def cone {R : Type*} [Ring R] {ι : Type*} [Fintype ι] (c : ι → R) (a : ι → X) {n : ℕ}
    (F : (Fin (n + 2) → X) → R) : (Fin (n + 1) → X) → R :=
  fun x => ∑ k, c k * F (Fin.cons (a k) x)

theorem cons_comp_succ_succAbove {n : ℕ} (a : X) (x : Fin (n + 1) → X) (j : Fin (n + 1)) :
    (fun l => (Fin.cons a x : Fin (n + 2) → X) ((Fin.succ j).succAbove l)) =
      Fin.cons a (fun l => x (j.succAbove l)) := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- The differential of a cochain evaluated at `Fin.cons b x`. -/
theorem d_cons {n : ℕ} (F : (Fin (n + 2) → X) → M) (b : X) (x : Fin (n + 2) → X) :
    d (n + 1) F (Fin.cons b x) = F x - d n (fun y => F (Fin.cons b y)) x := by
  rw [d_apply, Fin.sum_univ_succ, d_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.cons_succ, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, cons_comp_succ_succAbove,
    sub_eq_add_neg]

theorem d_mulLeft {R : Type*} [Ring R] (r : R) {n : ℕ} (F : (Fin (n + 1) → X) → R)
    (x : Fin (n + 2) → X) : d n (fun y => r * F y) x = r * d n F x :=
  (congrFun (d_comp (AddMonoidHom.mulLeft r) n F) x).symm

theorem d_cone {R : Type*} [Ring R] {ι : Type*} [Fintype ι] (c : ι → R) (a : ι → X) {n : ℕ}
    (F : (Fin (n + 2) → X) → R) (x : Fin (n + 2) → X) :
    d n (cone c a F) x = ∑ k, c k * d n (fun y => F (Fin.cons (a k) y)) x := by
  have h : cone c a F = ∑ k, fun y => c k * F (Fin.cons (a k) y) := by
    funext y
    simp only [cone, Finset.sum_apply]
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => d_mulLeft (c k) _ x

/-- The homotopy formula `d (cone F) + cone (d F) = F` when `∑ k, c k = 1`. -/
theorem d_cone_add_cone_d {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {c : ι → R}
    (hc : ∑ k, c k = 1) (a : ι → X) {n : ℕ} (F : (Fin (n + 2) → X) → R) :
    d n (cone c a F) + cone c a (d (n + 1) F) = F := by
  funext x
  rw [Pi.add_apply, d_cone]
  simp only [cone, d_cons, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
  abel

/-- A cocycle of positive degree is the differential of its cone when `∑ k, c k = 1`. -/
theorem d_cone_of_d_eq_zero {R : Type*} [Ring R] {ι : Type*} [Fintype ι] {c : ι → R}
    (hc : ∑ k, c k = 1) (a : ι → X) {n : ℕ} {F : (Fin (n + 2) → X) → R}
    (hF : d (n + 1) F = 0) : d n (cone c a F) = F := by
  have h := d_cone_add_cone_d hc a F
  rwa [hF, show cone c a (0 : (Fin (n + 3) → X) → R) = 0 by funext x; simp [cone],
    add_zero] at h

end Langlands.HomogeneousCochain
