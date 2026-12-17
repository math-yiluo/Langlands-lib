import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Data.ZMod.QuotientGroup

/-! # The subfield fixed by a power of a field automorphism -/

noncomputable section
set_option autoImplicit false
namespace Langlands.FieldTheory

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (σ : L ≃ₐ[F] L) (n : ℕ)

local notation "E" => FixedBy.intermediateField F L (σ ^ n)

/-- Restriction of an automorphism to the elements of period dividing `n`. -/
def periodicRestriction : E ≃ₐ[F] E where
  toFun x := ⟨σ x.val, by
    change (σ ^ n) (σ x.val) = σ x.val
    rw [← AlgEquiv.mul_apply, ← pow_succ, pow_succ', AlgEquiv.mul_apply]
    exact congrArg σ x.property⟩
  invFun x := ⟨σ.symm x.val, by
    change (σ ^ n) (σ.symm x.val) = σ.symm x.val
    apply σ.injective
    rw [← AlgEquiv.mul_apply, ← pow_succ', pow_succ, AlgEquiv.mul_apply, σ.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  commutes' x := Subtype.ext (σ.commutes x)

theorem periodicRestriction_pow : periodicRestriction σ n ^ n = 1 := by
  have h (x : E) (m : ℕ) : ((periodicRestriction σ n ^ m) x).val = (σ ^ m) x.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      exact congrArg σ ih
  ext x
  exact (h x n).trans x.property

variable (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F L))
include hσ

/-- The cyclic action on the period subfield has the original fixed field. -/
theorem periodicRestriction_isGaloisGroup : IsGaloisGroup (Subgroup.zpowers (periodicRestriction σ n)) F E where
  faithful := inferInstance
  commutes := inferInstance
  isInvariant := by
    constructor
    intro x hx
    have he : σ x.val = x.val := congrArg Subtype.val
      (hx ⟨periodicRestriction σ n, Subgroup.mem_zpowers _⟩)
    obtain ⟨a, ha⟩ := hσ x.val he
    exact ⟨a, Subtype.ext ha⟩

/-- The field fixed by a positive power has degree dividing the exponent,
even if the original field extension is transcendental. -/
theorem periodicSubfield_finite (hn : 0 < n) :
    FiniteDimensional F E ∧ Module.finrank F E ∣ n := by
  let G := Subgroup.zpowers (periodicRestriction σ n)
  have : Finite G := finite_zpowers.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, periodicRestriction_pow σ n⟩)
  have : IsGaloisGroup G F E := periodicRestriction_isGaloisGroup σ n hσ
  refine ⟨IsGaloisGroup.finiteDimensional G F E, ?_⟩
  rw [← IsGaloisGroup.card_eq_finrank G F E, Nat.card_zpowers]
  exact orderOf_dvd_of_pow_eq_one (periodicRestriction_pow σ n)

end Langlands.FieldTheory
