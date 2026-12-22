import Langlands.Endoscopy.Weighted.InvariantJet
import Langlands.Endoscopy.Weighted.ToralAlgorithm
import Langlands.Ngo.ToralQuotient
import Mathlib.FieldTheory.Finite.Basic

/-! # Lifting jets in a Levi quotient to the split toral Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

variable {D : BasedDatum} (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

/-- Polynomial action on the whole character lattice by the reflections of `S`. -/
def leviAction (S : Set D.I) :
    leviWeyl D S →* (toralAlgebra k D.X →ₐ[k] toralAlgebra k D.X) where
  toFun w := toralMap k w.val.toLinearMap
  map_one' := by
    apply toralAlgHom_ext
    intro χ
    rw [toralMap_linear]
    rfl
  map_mul' a b := by
    apply toralAlgHom_ext
    intro χ
    change toralMap k _ (toralLinear k χ) = toralMap k a.val.toLinearMap
      (toralMap k b.val.toLinearMap (toralLinear k χ))
    rw [toralMap_linear, toralMap_linear, toralMap_linear]
    rfl

@[simp] theorem leviAction_linear (S : Set D.I) (w : leviWeyl D S) (χ : D.X) :
    leviAction k S w (toralLinear k χ) = toralLinear k (w.val χ) :=
  toralMap_linear k w.val.toLinearMap χ

/-- Evaluate the toral algebra over the constant field at a geometric vector. -/
def toralValue (X : ToralPoint D K) : toralAlgebra k D.X →ₐ[k] K :=
  SymmetricAlgebra.lift (X.liftBaseChange k)

@[simp] theorem toralValue_linear (X : ToralPoint D K) (χ : D.X) :
    toralValue k X (toralLinear k χ) = X χ := by
  rw [toralValue, toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_one_tmul]

theorem toralValue_weylPoint (S : Set D.I) (w : leviWeyl D S) (X : ToralPoint D K) :
    toralValue k (weylPoint w.val X) = (toralValue k X).comp (leviAction k S w⁻¹) := by
  apply toralAlgHom_ext
  intro χ
  rw [AlgHom.comp_apply, leviAction_linear, toralValue_linear, toralValue_linear]
  rfl

/-- Agreement to depth `n` on all polynomial functions invariant under the Levi Weyl group. -/
def LeviInvariantJet (S : Set D.I) (v : AddValuation K (WithTop ℝ))
    (n : ℕ) (X Y : ToralPoint D K) : Prop :=
  InvariantJet (leviAction k S) v (toralValue k X) (toralValue k Y) (n : ℝ)

namespace LeviInvariantJet
variable [Finite k] (v : AddValuation K (WithTop ℝ))

theorem constant {x : k} (hx : x ≠ 0) : v (algebraMap k K x) = 0 := by
  let _ := Fintype.ofFinite k
  have hn : Fintype.card k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  have hp := congrArg (algebraMap k K) (FiniteField.pow_card_sub_one_eq_one x hx)
  rw [map_pow, map_one] at hp
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((v.ne_top_iff).mpr ((map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr hx))
  have h := congrArg v hp
  rw [v.map_pow, v.map_one, ← hr, ← WithTop.coe_nsmul, ← WithTop.coe_zero,
    WithTop.coe_inj, nsmul_eq_mul] at h
  rw [← hr, (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn), WithTop.coe_zero]

private def integers : Subalgebra k K where
  carrier := {x | 0 ≤ v x}
  add_mem' := fun ha hb => v.map_le_add ha hb
  mul_mem' := fun {a b} ha hb => by
    change 0 ≤ v (a * b)
    rw [v.map_mul]
    exact add_nonneg ha hb
  algebraMap_mem' x := by
    change 0 ≤ v (algebraMap k K x)
    by_cases hx : x = 0
    · simp [hx]
    · exact (constant k v hx).ge

private def integralPoint (X : ToralPoint D K) (hX : ∀ χ, 0 ≤ v (X χ)) :
    D.X →ₗ[ℤ] integers k v :=
  X.codRestrict ((integers k v).toSubmodule.restrictScalars ℤ) hX

private def integralValue (X : ToralPoint D K) (hX : ∀ χ, 0 ≤ v (X χ)) :
    toralAlgebra k D.X →ₐ[k] integers k v :=
  SymmetricAlgebra.lift ((integralPoint k v X hX).liftBaseChange k)

private theorem integralValue_coe (X : ToralPoint D K) (hX : ∀ χ, 0 ≤ v (X χ)) :
    (integers k v).val.comp (integralValue k v X hX) = toralValue k X := by
  apply toralAlgHom_ext
  intro χ
  rw [AlgHom.comp_apply, toralValue_linear, integralValue, toralLinear,
    SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_one_tmul]
  rfl

variable {k v} {S : Set D.I} {X Y : ToralPoint D K}

/-- A common translate approximates the prescribed integral vector in every character. -/
theorem exists_weylPoint {n : ℕ}
    (h : LeviInvariantJet k S v (Nat.card (leviWeyl D S) * (Nat.card (leviWeyl D S) * n)) X Y)
    (hX : ∀ χ, 0 ≤ v (X χ)) (hY : ∀ χ, 0 ≤ v (Y χ))
    (hW : IsUnit (Nat.card D.datum.weylGroup : K)) :
    ∃ w : leviWeyl D S, ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (weylPoint w.val Y χ - X χ) := by
  let R := integers k v
  let v' := v.comap R.val.toRingHom
  have hv (a : R) : 0 ≤ v' a := a.property
  have hw : (Nat.card (leviWeyl D S) : k) ≠ 0 := by
    have hu : IsUnit (Nat.card (leviWeyl D S) : K) :=
      isUnit_of_dvd_unit (map_dvd (Nat.castRingHom K) (leviWeyl_card_dvd S)) hW
    intro he
    exact hu.ne_zero (by simpa using congrArg (algebraMap k K) he)
  have hvw : v' (Nat.card (leviWeyl D S) : R) = 0 := by
    change v (R.val (Nat.card (leviWeyl D S) : R)) = 0
    rw [map_natCast, ← map_natCast (algebraMap k K)]
    exact constant k v hw
  have he : InvariantJet (leviAction k S) v' (integralValue k v X hX) (integralValue k v Y hY)
      (Nat.card (leviWeyl D S) • (Nat.card (leviWeyl D S) • ((n : ℝ) : WithTop ℝ))) := by
    intro a ha
    change _ ≤ v (R.val (_ - _))
    rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, integralValue_coe, integralValue_coe]
    simpa only [Nat.cast_mul, ← WithTop.coe_nsmul, nsmul_eq_mul] using h a ha
  obtain ⟨w, hw'⟩ := he.exists_translate hv hvw
  refine ⟨w, fun χ => ?_⟩
  have ht := hw' (toralLinear k (w.val.symm χ))
  change _ ≤ v (R.val (_ - _)) at ht
  rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, integralValue_coe, integralValue_coe,
    leviAction_linear, LinearEquiv.apply_symm_apply, toralValue_linear, toralValue_linear] at ht
  exact ht

end LeviInvariantJet
end Langlands.Endoscopy.Weighted
