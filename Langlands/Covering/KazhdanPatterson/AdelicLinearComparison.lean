import Langlands.Covering.KazhdanPatterson.AdelicDiagonal

/-! # Local matrix families and matrix units over a restricted product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter
open scoped RestrictedProduct

universe u v

section General

variable {ι : Type v} {E : ι → Type u} [∀ i, CommRing (E i)]
  (O : ∀ i, Subring (E i)) {r : ℕ} (L : ∀ i, Subgroup (GeneralLinear r (E i)))
  (hL : ∀ᶠ i in cofinite, L i = GeneralLinearGroup.integralSubgroup (Fin r) (O i))

local notation "R" => (Πʳ i, [E i, O i])
local notation "G" => (Πʳ i, [GeneralLinear r (E i), L i])

private abbrev evalRing (i : ι) : R →+* E i := RestrictedProduct.evalRingHom E i

private theorem matrix_ext_eval {M N : Matrix (Fin r) (Fin r) R}
    (h : ∀ i, (evalRing O i).mapMatrix M = (evalRing O i).mapMatrix N) : M = N := by
  apply Matrix.ext
  intro a b
  apply RestrictedProduct.ext
  intro i
  exact congrArg (fun M => M a b) (h i)

include hL in
/-- Evaluate a matrix unit over the restricted-product ring at all places. -/
def adelicLinearToRestricted : GeneralLinear r R →* G where
  toFun g := ⟨fun i => Matrix.GeneralLinearGroup.map (evalRing O i) g, by
    have he (g' : GeneralLinear r R) : ∀ᶠ i in cofinite, ∀ a b, g' a b i ∈ O i :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => (g' a b).eventually
    filter_upwards [hL, he g, he g⁻¹] with i hi hg hgi
    rw [hi, SetLike.mem_coe, GeneralLinearGroup.mem_integralSubgroup]
    exact ⟨hg, fun a b => by rw [← map_inv]; exact hgi a b⟩⟩
  map_one' := by
    apply RestrictedProduct.ext
    exact fun i => map_one (Matrix.GeneralLinearGroup.map (evalRing O i))
  map_mul' g h := by
    apply RestrictedProduct.ext
    exact fun i => map_mul (Matrix.GeneralLinearGroup.map (evalRing O i)) g h

private def assembleMatrix (x : G) : Matrix (Fin r) (Fin r) R := fun a b =>
  ⟨fun i => x i a b, by
    filter_upwards [x.eventually, hL] with i hx hi
    rw [hi] at hx
    exact ((GeneralLinearGroup.mem_integralSubgroup (Fin r) (O i) (x i)).mp hx).1 a b⟩

/-- Assemble a local family and its local inverses into a matrix unit over
    the restricted-product ring. -/
def adelicLinearOfRestricted (x : G) : GeneralLinear r R where
  val := assembleMatrix O L hL x
  inv := assembleMatrix O L hL x⁻¹
  val_inv := by
    apply matrix_ext_eval O
    intro i
    rw [map_mul, map_one]
    exact (x i).val_inv
  inv_val := by
    apply matrix_ext_eval O
    intro i
    rw [map_mul, map_one]
    exact (x i).inv_val

@[simp]
theorem adelicLinearOfRestricted_apply (x : G) (a b : Fin r) (i : ι) :
    adelicLinearOfRestricted O L hL x a b i = x i a b := rfl

/-- Matrix units over the restricted-product ring are the restricted product
    of the local general linear groups for any levels that agree with the
    integral levels at almost all places. -/
def adelicLinearRestrictedEquiv : G ≃* GeneralLinear r R where
  toFun := adelicLinearOfRestricted O L hL
  invFun := adelicLinearToRestricted O L hL
  left_inv x := by
    apply RestrictedProduct.ext
    intro i
    apply Units.ext
    rfl
  right_inv g := by
    apply Units.ext
    apply matrix_ext_eval O
    intro i
    rfl
  map_mul' g h := by
    apply Units.ext
    apply matrix_ext_eval O
    intro i
    rw [Units.val_mul, map_mul]
    rfl

end General

section Rational

variable {ι : Type v} {E : ι → Type u} [∀ i, Field (E i)]
  (O : ∀ i, Subring (E i)) {r : ℕ} (L : ∀ i, Subgroup (GeneralLinear r (E i)))
  (hL : ∀ᶠ i in cofinite, L i = GeneralLinearGroup.integralSubgroup (Fin r) (O i))
  {F : Type u} [Field F] (diagonal : F →+* (Πʳ i, [E i, O i]))
  (hK : ∀ᶠ i in cofinite, GeneralLinearGroup.integralSubgroup (Fin r) (O i) ≤ L i)

/-- The restricted rational diagonal becomes the entrywise rational map to
    matrices over the restricted-product ring. -/
theorem adelicLinearRestrictedEquiv_diagonal (g : GeneralLinear r F) :
    adelicLinearRestrictedEquiv O L hL (adelicLinearDiagonal O diagonal hK g) =
      Matrix.GeneralLinearGroup.map diagonal g := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  apply RestrictedProduct.ext
  intro i
  rfl

end Rational

end Langlands.KazhdanPatterson
