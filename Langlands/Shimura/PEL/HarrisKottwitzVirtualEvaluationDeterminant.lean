import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComponentIndex

/-! # Determinants of evaluations on a component -/
noncomputable section
open Module
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace CrystalPeriod

variable {M J L : Type} [Field M] [CharZero M] [Field J] [CharZero J] [Field L]
    [Algebra L M] (alg : Algebra ℚ M) {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I L M)
local notation "T" => J ⊗[ℚ] M

section Evaluation
variable {G : Type} [Field G] [CharZero G]
    (ι : J →+* G) (α : L →+* G) (f : I → (J ⊗[ℚ] M) →+ G)

/-- Pair the field basis, multiplied by `z`, with a family of functionals. -/
def evalMatrix (z : T) : Matrix I I G :=
  Matrix.of fun i j => f j (z * (1 ⊗ₜ[ℚ] b i))

theorem evalMatrix_det (h : ∀ j a c m, f j (a ⊗ₜ[ℚ] (c • m)) =
    ι a * α c * f j (1 ⊗ₜ[ℚ] m)) (z : T) :
    (evalMatrix alg b f z).det = componentNormOver alg ι α z * (evalMatrix alg b f 1).det := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let := α.toAlgebra
  let C := fun z : T => Algebra.leftMulMatrix (b.baseChange G) (componentMap ι α z)
  have hm (z : T) : evalMatrix _ b f z = (C z)ᵀ * evalMatrix _ b f 1 := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      have hc : C (z + w) = C z + C w := by simp only [C, map_add]
      rw [hc, Matrix.transpose_add, Matrix.add_mul, ← hz, ← hw]
      ext i j
      simp only [evalMatrix, Matrix.of_apply, Matrix.add_apply, add_mul, map_add]
    | tmul a m =>
      ext i j
      simp only [evalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        C, Algebra.leftMulMatrix_eq_repr_mul, componentMap_tmul, Basis.baseChange_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Basis.baseChange_repr_tmul,
        Algebra.smul_def]
      have hx (r : L) : algebraMap L G r = α r := rfl
      simp only [hx, mul_comm _ (ι a), ← h]
      rw [← map_sum, ← TensorProduct.tmul_sum, b.sum_repr]
  rw [hm, Matrix.det_mul, Matrix.det_transpose]
  exact congrArg (· * _) (Algebra.norm_eq_matrix_det (b.baseChange G) (componentMap ι α z)).symm

end Evaluation

section Frobenius
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing (WittVector p k)
local notation "ρ" => algebraMap W (F)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "σ'" => WittVector.FractionRing.frobenius p k
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective
private local instance : RingHomSurjective (σ).toRingHom := ⟨(σ).surjective⟩

variable {U V : Type} [AddCommGroup U] [Module (WittVector p k) U]
    [AddCommGroup V] [Module (WittVector p k) V]
    (u : Basis I (WittVector p k) U) (v : Basis I (WittVector p k) V)

/-- Evaluation at the members of the integral basis. -/
def onBasis (l₁ : (T) →+ V →ₗ[W] F) (j : I) : (T) →+ F where
  toFun x := l₁ x (v j)
  map_zero' := by simp
  map_add' := by simp

variable (ι : J →+* FractionRing (WittVector p k)) (α : L →+* FractionRing (WittVector p k))

/-- A Frobenius relation gives the difference of the two evaluation orders.
The component norm accounts for the factor on the field side. -/
theorem evalMatrix_frobenius (φ : U →ₛₗ[(σ).toRingHom] V)
    (l₀ : (T) →+ U →ₗ[W] F) (l₁ : (T) →+ V →ₗ[W] F)
    (h : ∀ y a c m, l₁ (a ⊗ₜ[ℚ] (c • m)) y = ι a * α c * l₁ (1 ⊗ₜ[ℚ] m) y)
    (z : T) (hf : ∀ m y, l₁ (z * (1 ⊗ₜ[ℚ] m)) (φ y) = (σ') (l₀ (1 ⊗ₜ[ℚ] m) y))
    (hu : (evalMatrix alg b (onBasis alg u l₀) 1).det ≠ 0) :
    wittOrder p k (evalMatrix alg b (onBasis alg u l₀) 1).det =
      wittOrder p k (componentNormOver alg ι α z) +
        wittOrder p k (evalMatrix alg b (onBasis alg v l₁) 1).det +
        wittOrder p k (ρ (frobeniusMatrix u v φ).det) := by
  have hm : (σ').toRingHom.mapMatrix (evalMatrix alg b (onBasis alg u l₀) 1) =
      evalMatrix alg b (onBasis alg v l₁) z * (ρ).mapMatrix (frobeniusMatrix u v φ) := by
    ext i j
    change (σ') (l₀ (1 * (1 ⊗ₜ[ℚ] b i)) (u j)) = _
    rw [one_mul, ← hf, ← v.sum_repr (φ (u j)), map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Algebra.smul_def, mul_comm]
    rfl
  have hd := congrArg Matrix.det hm
  rw [← RingHom.map_det, Matrix.det_mul, ← RingHom.map_det,
    evalMatrix_det alg b ι α (onBasis alg v l₁) (fun j => h (v j)) z] at hd
  have hn := ((σ').toRingHom.injective.ne hu)
  rw [map_zero, hd] at hn
  obtain ⟨ha, hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp ha
  refine (wittOrder_frobenius p k _).symm.trans ((congrArg (wittOrder p k) hd).trans ?_)
  rw [wittOrder_mul _ _ ha hc, wittOrder_mul _ _ hx hy]

open Matrix in
/-- Two blocks of evaluations at a field basis and its multiple by a
quadratic generator. -/
theorem det_eigenBlocks {G : Type} [Field G] (A B : Matrix I I G) (a b : G) :
    (fromBlocks A B (a • A) (b • B)).det =
      A.det * ((b - a) ^ Fintype.card I * B.det) := by
  let P := fromBlocks (1 : Matrix I I G) 0 ((-a) • (1 : Matrix I I G)) (1 : Matrix I I G)
  have hp : P.det = 1 := by simp [P]
  rw [← one_mul (det _), ← hp, ← det_mul]
  unfold P
  rw [fromBlocks_multiply,
    one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, one_mul, one_mul, one_mul, neg_smul, neg_add_cancel, neg_smul, neg_add_eq_sub,
    ← sub_smul, det_fromBlocks_zero₂₁, det_smul]

/-- With distinct reductions the block factor is a unit, so the two
component orders add to the full order. -/
theorem wittOrder_eigenBlocks (A B : Matrix I I F) (a b : W) (hab : IsUnit (a - b))
    (hn : (Matrix.fromBlocks A B (ρ a • A) (ρ b • B)).det ≠ 0) :
    A.det ≠ 0 ∧ B.det ≠ 0 ∧
    wittOrder p k (Matrix.fromBlocks A B (ρ a • A) (ρ b • B)).det =
      wittOrder p k A.det + wittOrder p k B.det := by
  rw [det_eigenBlocks, ← map_sub] at hn ⊢
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hz, hw⟩ := mul_ne_zero_iff.mp hy
  have hb : IsUnit (b - a) := neg_sub a b ▸ hab.neg
  obtain ⟨e, he⟩ := hb
  refine ⟨hx, hw, ?_⟩
  rw [wittOrder_mul _ _ hx hy, wittOrder_mul _ _ hz hw, wittOrder_pow, ← he]
  simp [wittOrder, wittValuation_unit]

end Frobenius
end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
