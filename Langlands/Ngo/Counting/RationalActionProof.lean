import Langlands.CategoryTheory.GroupoidCardinality.Basic
import Langlands.Ngo.Counting.RationalAction

/-! # Weighted counts for finite rational actions -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing
  Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v

namespace RationalActionPoint

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {P : Type v} [Group P] (A : P →* Aut X)

/-- Iterating the inverse automorphism amounts to acting by the corresponding
power of the inverse element. -/
private theorem inverse_pow (p : P) (n : ℕ) :
    (A p).asIso.symm.pow n = (A (p⁻¹ ^ n)).asIso := by
  induction n with
  | zero => rw [Iso.pow_zero, pow_zero, map_one, Aut.one_asIso]
  | succ n ih => rw [Iso.pow_succ, ih, pow_succ', map_mul, Aut.mul_asIso, map_inv, Aut.inv_asIso]

variable [Fintype P] [Finite k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The degree-one trace of the inverse automorphism counts the points in the
fibre over the original twist. -/
theorem twistTrace_eq_card (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (p : P) :
    twistTrace A ℓ p = (Nat.card (FixedTwist p (frobenius A)) : PadicAlgCl ℓ) := by
  have he : ∃ n > 0, (A p).asIso.symm.pow n = Iso.refl X := by
    refine ⟨Fintype.card P, Fintype.card_pos, ?_⟩
    rw [inverse_pow, pow_card_eq_one, map_one, Aut.one_asIso]
  unfold twistTrace
  dsimp only
  rw [weilPointCount ℓ _ he, map_natCast, Nat.card_congr (fixedTwistEquiv A p)]

end RationalActionPoint

open RationalActionPoint

/-- The twisted groupoid has finite mass given by the character average of
compactly supported traces. -/
theorem rationalActionCount : RationalActionCountStatement.{u, v} := by
  intro k _ _ X _ _ _ P _ _ A
  let fibre (p : P) : Fintype (FixedTwist p (frobenius A)) := by
    have : Finite (frobeniusFixedPoints (A p).asIso.symm 1) :=
      finite_frobeniusFixedPoints _ 0
    have := Finite.of_equiv _ (fixedTwistEquiv A p).symm
    exact Fintype.ofFinite _
  let e : TwistedPoint (MulEquiv.refl P) (frobenius A) (equivariant A) ≃
      Σ p : P, FixedTwist p (frobenius A) :=
    { toFun := fun x => ⟨x.twist, x.point, x.fixed⟩
      invFun := fun x => ⟨x.2.val, x.1, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofEquiv _ e.symm
  obtain ⟨H, h⟩ := basic.{v, 0, max u v, 0, 0}.2.2 P
    (TwistedPoint (MulEquiv.refl P) (frobenius A) (equivariant A))
  refine ⟨H, ?_⟩
  intro ℓ _ _ _ χ
  rw [h]
  congr 1
  calc
    _ = ∑ x : Σ p : P, FixedTwist p (frobenius A), (χ x.1 : PadicAlgCl ℓ) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, twistTrace_eq_card,
        Nat.card_eq_fintype_card]

end Langlands.Ngo.Counting
