import Langlands.Endoscopy.Weighted.DiagonalFixedBasis
import Langlands.CommutativeAlgebra.AdaptedNoetherNormalization
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Avoiding a polynomial on the fixed coefficient vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]

section Basis
variable {A J : Type*} [Finite A] [Fintype J]

/-- Coordinates of the general vector expressed in the basis `b`. -/
def basisForms (b : Module.Basis J K (A → K)) (i : A) : MvPolynomial J K :=
  ∑ j, X j * C (b j i)

omit [Finite A] in
theorem basisForms_degree (b : Module.Basis J K (A → K)) (i : A) :
    (basisForms b i).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  simp

set_option backward.isDefEq.respectTransparency true in
omit [Finite A] in
theorem eval_basisForms (b : Module.Basis J K (A → K)) (x : J → K) (f : MvPolynomial A K) :
    eval x (aeval (basisForms b) f) = eval (∑ j, x j • b j) f := by
  have he : (fun i => eval x (basisForms b i)) = ∑ j, x j • b j := by
    funext i
    rw [basisForms, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_X, eval_C]
    rfl
  rw [← he]
  exact aeval_bind₁ x (basisForms b) f

variable (k)

/-- The image of the ground field in `K` is a grid of size `Nat.card k`. -/
theorem exists_grid_ne_zero {f : MvPolynomial A K} (hf : f ≠ 0)
    (hd : f.totalDegree < Nat.card k) :
    ∃ x : A → k, eval (fun i => algebraMap k K (x i)) f ≠ 0 := by
  classical
  let := Fintype.ofFinite k
  let S := Finset.univ.image (algebraMap k K)
  have hc : S.card = Nat.card k := by
    rw [Finset.card_image_of_injective _ (algebraMap k K).injective,
      Finset.card_univ, Nat.card_eq_fintype_card]
  by_contra! he
  apply hf
  refine eq_zero_of_eval_zero_at_prod_finset f (fun _ => S) (fun i => ?_) ?_
  · rw [hc]
    exact lt_of_le_of_lt (degreeOf_le_totalDegree f i) hd
  · intro x hx
    choose y hy using fun i => (Finset.mem_image.mp (hx i))
    have hxy : (fun i => algebraMap k K (y i)) = x := funext fun i => (hy i).2
    rw [← hxy]
    exact he y

/-- A nonzero polynomial of total degree below the base cardinality is nonzero
on a base-linear combination of the given basis vectors. -/
theorem exists_basis_ne_zero (b : Module.Basis J K (A → K)) {f : MvPolynomial A K}
    (hf : f ≠ 0) (hd : f.totalDegree < Nat.card k) :
    ∃ c : J → k, eval (∑ j, c j • b j) f ≠ 0 := by
  have hne : aeval (basisForms b) f ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := exists_grid_ne_zero k hf hd
    let v : A → K := fun i => algebraMap k K (x i)
    have h := eval_basisForms b (fun j => b.repr v j) f
    rw [he, map_zero, b.sum_repr] at h
    exact hx h.symm
  have hdeg := (Langlands.CommutativeAlgebra.totalDegree_aeval_le
    (basisForms b) (basisForms_degree b) f).trans_lt hd
  obtain ⟨c, hc⟩ := exists_grid_ne_zero k hne hdeg
  rw [eval_basisForms] at hc
  exact ⟨c, by simpa only [algebraMap_smul] using hc⟩

end Basis

variable [Finite K] {n : ℕ} [NeZero n] {P : DiagonalPencil k K n} {s : Bool}
  {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
  {δ : rootsOfUnity n K →* D.Aut}

local notation "I" => Fin (Module.finrank ℤ U)
local notation "G" => Gal(K/k) × rootsOfUnity n K

/-- Polynomial avoidance with all stabilizer equations imposed. -/
theorem FibrePoint.exists_fixed_ne_zero (o : P.FibrePoint s) (h : LinearAction T δ)
    {f : MvPolynomial I K} (hf : f ≠ 0) (hd : f.totalDegree < Nat.card k) :
    ∃ v : I → K, eval v f ≠ 0 ∧ ∀ g : G, o.move g = o → carry T δ g v = v := by
  classical
  obtain ⟨J, b, hb⟩ := o.exists_fixed_basis h
  let := Fintype.ofFinite J
  obtain ⟨c, hc⟩ := exists_basis_ne_zero k b hf hd
  refine ⟨_, hc, fun g hg => ?_⟩
  change carryLinear T δ g _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, show carryLinear T δ g (b j) = b j from hb j g hg]

end Langlands.Endoscopy.Weighted.DiagonalPencil
