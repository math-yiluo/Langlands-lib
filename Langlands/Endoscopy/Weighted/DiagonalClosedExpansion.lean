import Langlands.Endoscopy.Weighted.DedekindSeries
import Langlands.Endoscopy.Weighted.DiagonalInertia

/-! # Expansions at closed points of the diagonal cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open IsLocalRing
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

universe u v

private theorem exists_parameter {A B : Type*} [CommRing A] [CommRing B] [Algebra B A]
    [IsDedekindDomain A] {Q : Ideal A} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (he : Q.ramificationIdx B = 1) :
    ∃ t : B, Irreducible (algebraMap A (Localization.AtPrime Q) (algebraMap B A t)) := by
  let D := Localization.AtPrime Q
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hQ D
  rw [Ideal.ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
    Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff] at he
  let m := maximalIdeal D
  let p := Q.under B
  have hn : ¬ p ≤ (m ^ 2).comap (algebraMap B D) := by
    rw [← Ideal.map_le_iff_le_comap, he]
    exact (Ideal.pow_lt_self m (IsDiscreteValuationRing.not_a_field D)
      Ideal.IsPrime.ne_top' 2 le_rfl).not_ge
  obtain ⟨t, ht, ht'⟩ := Set.not_subset.mp hn
  have hm : algebraMap B D t ∈ m := by
    rw [show m = p.map (algebraMap B D) from he.symm]
    exact Ideal.mem_map_of_mem (algebraMap B D) ht
  refine ⟨t, ?_⟩
  change Irreducible (algebraMap A D (algebraMap B A t))
  rw [← IsScalarTower.algebraMap_apply]
  refine ⟨mem_nonunits_iff.mp hm, ?_⟩
  intro a b hab
  by_contra! h
  apply ht'
  change algebraMap B D t ∈ m ^ 2
  rw [sq, hab]
  exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr h.1) (mem_nonunits_iff.mpr h.2)

variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) [NeZero n]
  (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal]

/-- An expansion of the covering chart with a parameter on the quotient chart. -/
structure ClosedExpansion where
  t : P.deckFixed s
  expansion : DedekindExpansion Q t.val

theorem closed_ne_bot : Q ≠ ⊥ := by
  have hf := P.finite_deck_residue s Q
  intro h
  rw [h] at hf
  have : Finite (P.rationalPatch s) := Finite.of_surjective _ (RingEquiv.quotientBot _).surjective
  have : Finite (Polynomial k) := Finite.of_injective _ (P.injective_project s)
  exact not_finite (Polynomial k)

theorem closedExpansion_nonempty : Nonempty (P.ClosedExpansion s Q) := by
  have := P.finite_deck_residue s Q
  obtain ⟨t, ht⟩ := exists_parameter (P.closed_ne_bot s Q) (P.deck_ramificationIdx s Q)
  obtain ⟨p, hp, d, hp', _⟩ := @FiniteField.card' k _ (Fintype.ofFinite k)
  have : Fact p.Prime := ⟨hp'⟩
  have : CharP (P.rationalPatch s) p :=
    ((algebraMap k (P.rationalPatch s)).charP_iff (algebraMap k _).injective p).mp hp
  obtain ⟨e⟩ := DedekindExpansion.nonempty Q (P.closed_ne_bot s Q) p ht
  exact ⟨t, e⟩

namespace ClosedExpansion
variable {P s Q} (E : P.ClosedExpansion s Q) {L : Type v} [Field L] [Algebra k L]
  (j : (P.rationalPatch s ⧸ Q) →ₐ[k] L)

/-- Expansion with coefficients in a given extension of the residue field. -/
def series : P.rationalPatch s →ₐ[k] PowerSeries L where
  __ := E.expansion.baseChange j.toRingHom
  commutes' x := by
    refine (E.expansion.constant j.toRingHom (algebraMap k _) x).trans ?_
    rw [PowerSeries.algebraMap_apply]
    exact congrArg PowerSeries.C ((j.comp (Ideal.Quotient.mkₐ k Q)).commutes x)

omit [NeZero n] in
theorem injective : Function.Injective (E.series j) := by
  let := Ideal.Quotient.field Q
  exact (PowerSeries.map_injective j.toRingHom j.injective).comp E.expansion.injective

omit [NeZero n] [Q.IsMaximal] in
theorem parameter : E.series j E.t.val = PowerSeries.X := E.expansion.baseChange_parameter _

omit [NeZero n] [Q.IsMaximal] in
theorem reduction (a : P.rationalPatch s) :
    PowerSeries.constantCoeff (E.series j a) = j (Ideal.Quotient.mk Q a) :=
  E.expansion.baseChange_reduction _ _

/-- The deck Frobenius acts by the lower residue field Frobenius on coefficients. -/
theorem frobenius (φ : L →+* L)
    (hφ : ∀ x, φ x = x ^ Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)))
    (a : P.rationalPatch s) :
    E.series j (P.rationalDeck s (P.deckFrob s Q) a) = PowerSeries.map φ (E.series j a) := by
  have := P.finite_deck_residue s Q
  apply E.expansion.equivariant j.toRingHom (P.rationalDeck s (P.deckFrob s Q)).toRingHom φ
    (E.t.property _) _ a
  intro x
  have h : Ideal.Quotient.mk Q (P.rationalDeck s (P.deckFrob s Q) x) =
      Ideal.Quotient.mk Q x ^ Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)) :=
    (P.deckFrob_spec s Q).mk_apply x
  rw [hφ, ← map_pow]
  exact congrArg j h

end ClosedExpansion
end Langlands.Endoscopy.Weighted.DiagonalPencil
