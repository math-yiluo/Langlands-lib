import Langlands.CommutativeAlgebra.TameBranchDiscriminantStatement
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.TameDifferent
import Mathlib.RingTheory.RamificationInertia.Basic
import Langlands.LocalField.DVRDiscriminantDifferentProof
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure

/-! # Discriminant of the ring of integers of a tame branch -/

namespace Langlands.CommutativeAlgebra

open IsLocalRing Stacks.DiscreteValuationRing.Ramification

universe u v w

private theorem differentPower {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (I : Ideal B) (hne : I ≠ ⊥) (d : ℕ)
    (h : (UniqueFactorizationMonoid.normalizedFactors I).count (maximalIdeal B) = d) :
    I = maximalIdeal B ^ d := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hI⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at hI
  have hp := (Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field B)
    (inferInstance : (maximalIdeal B).IsPrime)).irreducible
  rw [hI, hp.normalizedFactors_pow, normalize_eq, Multiset.count_replicate_self] at h
  exact h ▸ hI

private theorem orderFromSpan {k : Type*} [Field k] {f : PowerSeries k} {n : ℕ}
    (h : Ideal.span {f} = maximalIdeal (PowerSeries k) ^ n) : f.order = ↑n := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  rw [← add_zero f.order, ← PowerSeries.order_zero_of_isUnit u.isUnit,
    ← PowerSeries.order_mul, hu, PowerSeries.order_X_pow]

/-- A branch of degree less than the characteristic contributes its degree minus one
to the order of the trace discriminant. -/
theorem tameBranchDiscriminant : TameBranchDiscriminantStatement.{u,v,w} := by
  intro k _ _ p _ L _ _ _ _ _ _ hn ι _ _ b
  let A := PowerSeries k
  let K := LaurentSeries k
  let B := ↥(integralClosure (PowerSeries k) L)
  have hD : IsDiscreteValuationRing B := isDiscreteValuationRing_integralClosure A K L
  have hfr : IsFractionRing B L := isFractionRing_integralClosure A K L
  have hfin : Module.Finite A B := IsIntegralClosure.finite A K L B
  have hl : IsLocalHom (algebraMap A B) := isLocalHom_algebraMap_integralClosure A K L
  have htf := Langlands.LocalField.isTorsionFree_of_isFractionRing_tower A B K L
  have hA : maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  let e : ResidueField A ≃+* k := PowerSeries.residueFieldOfPowerSeries
  have hclosed : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv k _ e.symm
  have hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B) := by infer_instance
  have hf : (maximalIdeal B).inertiaDeg A = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A)]
    let g : ResidueField A ≃ₐ[ResidueField A] ResidueField B :=
      AlgEquiv.ofBijective (Algebra.ofId _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact g.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
  have he : (maximalIdeal B).ramificationIdx A = Module.finrank K L := by
    let : Unique ((maximalIdeal A).primesOver B) :=
      { default := ⟨maximalIdeal B, inferInstance, inferInstance⟩
        uniq := fun q => Subtype.ext (IsLocalRing.eq_maximalIdeal
          (Ideal.IsMaximal.of_liesOver_isMaximal q.val (maximalIdeal A))) }
    have hfree : Module.Free A B := Module.Free.of_basis b
    have h := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
    rw [Fintype.sum_unique] at h
    rw [IsFractionRing.finrank_eq A K B L, ← h, ← mul_one ((maximalIdeal B).ramificationIdx A)]
    exact congrArg ((maximalIdeal B).ramificationIdx A * ·) hf.symm
  have ht : ((maximalIdeal B).ramificationIdx A : ResidueField A) ≠ 0 := by
    intro hz
    apply_fun e at hz
    rw [map_natCast, map_zero, he, CharP.cast_eq_zero_iff k p] at hz
    exact (Nat.not_dvd_of_pos_of_lt Module.finrank_pos hn) hz
  have hs := TameDifferent.isSeparable_fractionRing A (B := B) K L
  have hsep' : Algebra.IsSeparable (A ⧸ maximalIdeal A) (B ⧸ maximalIdeal B) := hsep
  have hc := TameDifferent.count_normalizedFactors_differentIdeal_of_isSeparable
    A K L (maximalIdeal B) hA ht
  rw [he] at hc
  have hd := differentPower (differentIdeal A B) differentIdeal_ne_bot _ hc
  have hu := (Langlands.LocalField.dvrDiscriminantDifferent A B K L b).2 _ hd
  rw [hf, one_mul] at hu
  exact orderFromSpan hu

end Langlands.CommutativeAlgebra
