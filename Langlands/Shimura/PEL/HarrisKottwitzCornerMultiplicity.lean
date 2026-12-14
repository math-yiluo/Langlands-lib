import Langlands.Shimura.PEL.HarrisKottwitzMatrixUnitGenerator
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots

/-! # Recovering geometric multiplicities from the determinant -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module LinearMap

variable {k X S : Type*} [Field k] [AddCommGroup X] [Module k X] [Module.Finite k X]
  [DecidableEq S] {n : ℕ}

theorem det_scale_projection {P : Module.End k X} (h : IsIdempotentElem P) (t : k) :
    LinearMap.det (1 + (t - 1) • P) = t ^ finrank k (range P) := by
  let e := (range P).prodEquivOfIsCompl (ker P) h.isCompl
  let f : Module.End k (range P × ker P) :=
    LinearMap.prodMap (t • (1 : Module.End k (range P))) (1 : Module.End k (ker P))
  have he : 1 + (t - 1) • P = e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (y.val + z.val) + (t - 1) • P (y.val + z.val) = t • y.val + z.val
    rw [map_add, h.mem_range_iff.mp y.property, mem_ker.mp z.property, add_zero,
      sub_smul, one_smul]
    abel
  rw [he, LinearMap.det_conj]
  simp [f, LinearMap.det_prodMap, LinearMap.det_smul]

/-- The diagonal element scaling one coordinate at one embedding. -/
def cornerScale (s : S) (i : Fin n) (t : k) : S → Matrix (Fin n) (Fin n) k :=
  1 + (t - 1) • splitUnit k s i i

theorem cornerScale_det (s u : S) (i : Fin n) (t : k) :
    (cornerScale s i t u).det = if u = s then t else 1 := by
  by_cases hu : u = s
  · subst u
    have he : cornerScale s i t s = Matrix.diagonal (fun j => if j = i then t else 1) := by
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hab : a = b <;>
        simp_all [cornerScale, splitUnit, eq_comm]
    rw [he, Matrix.det_diagonal]
    simp
  · simp [cornerScale, splitUnit, hu]

theorem det_cornerScale (a : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X)
    (s : S) (i : Fin n) (t : k) :
    LinearMap.det (a (cornerScale s i t)) = t ^ finrank k (range (a (splitUnit k s i i))) := by
  rw [cornerScale, map_add, map_one, map_smul]
  apply det_scale_projection
  unfold IsIdempotentElem
  rw [← map_mul]
  congr 1
  funext u
  by_cases h : u = s <;> simp [splitUnit, h]

theorem finrank_corner_of_det [Fintype S] [Infinite k]
    (a : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X)
    (w : S → ℕ) (h : ∀ x, LinearMap.det (a x) = ∏ u, (x u).det ^ w u)
    (s : S) (i : Fin n) : finrank k (range (a (splitUnit k s i i))) = w s := by
  have he (t : k) : t ^ finrank k (range (a (splitUnit k s i i))) = t ^ w s := by
    rw [← det_cornerScale, h, Finset.prod_eq_single s]
    · simp [cornerScale_det]
    · intro u _ hu
      simp [cornerScale_det, hu]
    · simp
  have hp : (Polynomial.X : Polynomial k) ^ finrank k (range (a (splitUnit k s i i))) =
      Polynomial.X ^ w s := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa [he] using (Set.infinite_univ : (Set.univ : Set k).Infinite)
  simpa using congrArg Polynomial.natDegree hp

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
