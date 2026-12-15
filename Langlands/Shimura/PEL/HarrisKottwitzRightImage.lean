import Langlands.Shimura.PEL.HarrisKottwitzMatrixUnitGenerator
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Multiplicities in the image of right multiplication -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module
open scoped Matrix
set_option quotPrecheck false
variable {k X S : Type*} [Field k] [AddCommGroup X] [Module k X]
    [DecidableEq S] {n : ℕ}
local notation "V" => (S → Matrix (Fin n) (Fin n) k)

/-- An equivariant realization of a left module as the image of right
multiplication by a given family of matrices. -/
structure RightImage (a : V →ₐ[k] Module.End k X) (m : V) where
  incl : X →ₗ[k] V
  inj : Function.Injective incl
  image : LinearMap.range incl = LinearMap.range (LinearMap.mulRight k m)
  equivariant : ∀ z x, incl (a z x) = z * incl x

namespace RightImage
variable (s : S) (i : Fin n)

private def putRow : (Fin n → k) →ₗ[k] V where
  toFun x t := Matrix.of fun j l => if t = s ∧ j = i then x l else 0
  map_add' x y := by ext t j l; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; split <;> simp
  map_smul' c x := by ext t j l; simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]; split <;> simp

private theorem putRow_injective : Function.Injective (putRow (k := k) s i) := by
  intro x y he
  funext l
  simpa [putRow] using congrArg (fun z : V => z s i l) he

private theorem row_eq (m x : V) : splitUnit k s i i * (x * m) =
    putRow s i ((m s)ᵀ.mulVecLin (x s i)) := by
  ext t j l
  by_cases ht : t = s
  · subst t
    by_cases hj : j = i
    · subst j
      simp only [Pi.mul_apply, splitUnit, Pi.single_eq_same, Matrix.single_mul_apply_same, one_mul]
      simp [putRow, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · simp [splitUnit, putRow, hj]
  · simp [splitUnit, putRow, ht]

private theorem image_corner (m : V) :
    (LinearMap.range (LinearMap.mulRight k m)).map (LinearMap.mulLeft k (splitUnit k s i i)) =
    (LinearMap.range (m s)ᵀ.mulVecLin).map (putRow s i) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨x s i, rfl⟩, (row_eq s i m x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    let y : V := fun _ => Matrix.of fun _ => x
    exact ⟨_, ⟨y, rfl⟩, row_eq s i m y⟩

variable {a : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X} {m : S → Matrix (Fin n) (Fin n) k} (h : RightImage a m)
include h in
/-- Each diagonal corner of the left action has the rank of the corresponding
matrix in the right multiplier. -/
theorem corner : finrank k (LinearMap.range (a (splitUnit k s i i))) = (m s).rank := by
  let e := splitUnit k s i i
  have he : (LinearMap.range (a e)).map h.incl =
      (LinearMap.range h.incl).map (LinearMap.mulLeft k e) := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩,(h.equivariant e x).symm⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩,h.equivariant e x⟩
  rw [(Submodule.equivMapOfInjective h.incl h.inj _).finrank_eq, he, h.image,
    image_corner, ← (Submodule.equivMapOfInjective _ (putRow_injective s i) _).finrank_eq]
  exact Matrix.rank_transpose _

end RightImage
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
