import Langlands.Algebra.CyclicSemilinearFixedSpan
import Langlands.Galois.FiniteField.ComparisonProof
import Langlands.Endoscopy.Weighted.InfinityCartan
import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # Regular toral vectors with prescribed Frobenius action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Galois.FiniteField

variable {D : BasedDatum} {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Simultaneously apply a field automorphism and precompose on characters. -/
def toralTwist (σ : K ≃ₐ[k] K) (w : D.X ≃ₗ[ℤ] D.X) : AddMonoid.End (ToralPoint D K) where
  toFun X := σ.toRingEquiv.toAddEquiv.toAddMonoidHom.toIntLinearMap.comp (X.comp w.toLinearMap)
  map_zero' := by ext χ; exact map_zero σ
  map_add' X Y := by ext χ; exact map_add σ (X (w χ)) (Y (w χ))

namespace toralTwist

variable (σ : K ≃ₐ[k] K) (w : D.X ≃ₗ[ℤ] D.X)

theorem apply (X : ToralPoint D K) (χ : D.X) : toralTwist σ w X χ = σ (X (w χ)) := rfl

theorem pow_apply (n : ℕ) (X : ToralPoint D K) (χ : D.X) :
    (toralTwist σ w ^ n) X χ = (σ ^ n) (X ((w ^ n) χ)) := by
  induction n generalizing χ with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (toralTwist σ w), pow_succ' σ, pow_succ w]
    change σ ((toralTwist σ w ^ n) X (w χ)) = σ ((σ ^ n) (X ((w ^ n) (w χ))))
    rw [ih]

theorem smul (a : K) (X : ToralPoint D K) :
    toralTwist σ w (a • X) = σ a • toralTwist σ w X := by
  ext χ
  exact map_mul σ a (X (w χ))

theorem fixed_iff (X : ToralPoint D K) :
    toralTwist σ w X = X ↔ ∀ χ, σ (X χ) = weylPoint w X χ := by
  constructor
  · intro h χ
    have he := LinearMap.congr_fun h (w.symm χ)
    rwa [apply, LinearEquiv.apply_symm_apply] at he
  · intro h
    ext χ
    have he : σ (X (w χ)) = X (w.symm (w χ)) := h (w χ)
    rwa [LinearEquiv.symm_apply_apply] at he

variable [Finite K]

private theorem separating :
    ∃ a : K, Pairwise fun i j : Fin (orderOf σ) =>
      IsUnit (((σ.toRingEquiv : RingAut K) ^ (i : ℕ)) a -
        ((σ.toRingEquiv : RingAut K) ^ (j : ℕ)) a) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top k K
  have hgen : Algebra.adjoin k {a} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, ha]
    rfl
  refine ⟨a, fun i j hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij ?_)⟩
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := σ) i.isLt j.isLt
  have he : (σ ^ i.val).toAlgHom = (σ ^ j.val).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change (σ ^ i.val) a = (σ ^ j.val) a
    simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, AlgEquiv.coe_toRingEquiv] using h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

theorem span (hw : w ^ orderOf σ = 1) :
    Submodule.span K {X : ToralPoint D K | toralTwist σ w X = X} = ⊤ := by
  obtain ⟨a, ha⟩ := separating σ
  refine span_cyclicSemilinear_fixed_eq_top (σ.toRingEquiv : RingAut K) (toralTwist σ w)
    (orderOf_pos σ) ?_ (smul σ w) a ha
  ext X χ
  rw [pow_apply, hw, pow_orderOf_eq_one]
  rfl

private theorem root_nonzero (hw : w ^ orderOf σ = 1)
    (Z : ToralPoint D K) (hZ : ToralRegular Z) (i : D.I) :
    ∃ X : ToralPoint D K, toralTwist σ w X = X ∧ X (D.datum.root i) ≠ 0 := by
  by_contra! h
  have hz : Z ∈ Submodule.span K {X : ToralPoint D K | toralTwist σ w X = X} := by
    rw [span σ w hw]
    trivial
  apply hZ i
  clear hZ
  induction hz using Submodule.span_induction with
  | mem X hX => exact h X hX
  | zero => rfl
  | add X Y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, zero_add]
  | smul a X _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- In the fixed set, avoid all ambient root hyperplanes using scalars in `k`. -/
theorem exists_regular [Finite k] (hw : w ^ orderOf σ = 1)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) (hq : Nat.card D.I < Nat.card k) :
    ∃ X : ToralPoint D K, ToralRegular X ∧ ∀ χ, σ (X χ) = weylPoint w X χ := by
  classical
  obtain ⟨Z⟩ := InfinityCartan.nonempty D K
    (by simpa only [map_natCast] using hW.map (algebraMap k K))
    (hq.trans_le (Nat.card_le_card_of_injective _ (algebraMap k K).injective))
  let := Fintype.ofFinite D.I
  suffices h : ∀ s : Finset D.I, ∃ X : ToralPoint D K, toralTwist σ w X = X ∧
      ∀ j ∈ s, X (D.datum.root j) ≠ 0 by
    obtain ⟨X, hX, hreg⟩ := h Finset.univ
    exact ⟨X, fun i => hreg i (Finset.mem_univ i), (fixed_iff σ w X).mp hX⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨X, hX, hx⟩ := ih
    obtain ⟨Y, hY, hy⟩ := root_nonzero σ w hw Z.point Z.regular i
    let bad (j : D.I) := Function.invFun (algebraMap k K)
      (-Y (D.datum.root j) / X (D.datum.root j))
    have hbad : ¬Function.Surjective bad :=
      fun he => hq.not_ge (Nat.card_le_card_of_surjective bad he)
    obtain ⟨t, ht⟩ := not_forall.mp hbad
    refine ⟨Y + algebraMap k K t • X, ?_, fun j hj => ?_⟩
    · rw [map_add, smul, σ.commutes, hX, hY]
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hzero : X (D.datum.root j) = 0
    · have hji := (Finset.mem_insert.mp hj).resolve_right (fun h => hx j h hzero)
      rw [hzero, mul_zero, add_zero, hji]
      exact hy
    · intro h
      refine ht ⟨j, ?_⟩
      unfold bad
      rw [(div_eq_iff hzero).mpr (neg_eq_of_add_eq_zero_right h)]
      exact Function.leftInverse_invFun (algebraMap k K).injective t

end toralTwist

theorem exists_regular_frobenius (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Finite K] (w : D.X ≃ₗ[ℤ] D.X) (hw : w ^ Module.finrank k K = 1)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) (hq : Nat.card D.I < Nat.card k) :
    ∃ X : ToralPoint D K, ToralRegular X ∧
      ∀ χ, arithmetic k K (X χ) = weylPoint w X χ :=
  toralTwist.exists_regular (arithmetic k K) w (by rwa [arithmetic_order]) hW hq

end Langlands.Endoscopy.Weighted
