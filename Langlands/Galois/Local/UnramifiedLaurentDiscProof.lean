import Langlands.Galois.Local.UnramifiedLaurentDisc
import Langlands.CommutativeAlgebra.PerfectDiscProof
import Langlands.CommutativeAlgebra.DvrCompletion
import Langlands.Galois.FiniteField.ComparisonProof
import Langlands.BaseChange.Unitary.LangGeneralLinear

/-! # Frobenius-compatible coordinates on unramified integers -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel IsLocalRing

universe u

private theorem coordinates (k K : Type u) [Field k] [Finite k] [Field K]
    [Algebra k K] [IsAlgClosure k K] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    (i : PowerSeries k →+* R) (hi : Irreducible (i PowerSeries.X))
    (s : K ≃+* ResidueField R)
    (hs : ∀ a, residue R (i (PowerSeries.C a)) = s (algebraMap k K a))
    (φ : R →+* R) (hφ : φ (i PowerSeries.X) = i PowerSeries.X)
    (hr : ∀ x, residue R (φ x) = residue R x ^ Nat.card k) :
    ∃ e : PowerSeries K ≃+* R,
      (∀ x, e (PowerSeries.map (algebraMap k K) x) = i x) ∧
      ∀ x, φ (e x) = e (PowerSeries.map (Galois.FiniteField.arithmetic k K).toRingHom x) := by
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP R p := CharP.of_ringHom_of_ne_zero (i.comp PowerSeries.C) p hp.out.ne_zero
  have : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  have : CharP (ResidueField R) p := CharP.of_ringHom_of_ne_zero (residue R) p hp.out.ne_zero
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed (ResidueField R) := IsAlgClosed.of_ringEquiv _ _ s
  obtain ⟨d, ⟨hd, hc, hrel⟩, -⟩ := CommutativeAlgebra.perfectDisc.{u,u} p R _ hi
  let b : PowerSeries K ≃+* PowerSeries (ResidueField R) :=
    RingEquiv.ofBijective (PowerSeries.map s.toRingHom)
      ⟨PowerSeries.map_injective _ s.injective, PowerSeries.map_surjective _ s.surjective⟩
  let e := b.trans d
  have he (x : PowerSeries K) : e x = d (PowerSeries.map s.toRingHom x) := rfl
  refine ⟨e, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [he, hrel k (s.toRingHom.comp (algebraMap k K)) i rfl hs x, PowerSeries.map_comp]
    rfl
  · let f := (Galois.FiniteField.arithmetic k K).toRingHom
    have hx : (φ.comp e.toRingHom) PowerSeries.X = i PowerSeries.X := by
      change φ (e PowerSeries.X) = _
      rw [he, PowerSeries.map_X, hd, hφ]
    have ha (a : K) : residue R ((φ.comp e.toRingHom) (PowerSeries.C a)) =
        (s.toRingHom.comp f) a := by
      change residue R (φ (e (PowerSeries.C a))) = s (Galois.FiniteField.arithmetic k K a)
      rw [hr, he, PowerSeries.map_C, hc, Galois.FiniteField.arithmetic_apply, map_pow]
      rfl
    have h := hrel K (s.toRingHom.comp f) (φ.comp e.toRingHom) hx ha x
    rw [PowerSeries.map_comp] at h
    exact h

private theorem extendCoefficients {k l : Type u} [Field k] [Field l]
    (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra l L]
    [IsAlgClosure k K] [IsAlgClosure l L] (r : k ≃+* l) :
    ∃ s : K ≃+* L, ∀ a, s (algebraMap k K a) = algebraMap l L (r a) :=
  ⟨IsAlgClosure.equivOfEquiv K L r, IsAlgClosure.equivOfEquiv_algebraMap K L r⟩

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option maxHeartbeats 1000000 in
/-- The unramified integral comparison, with arithmetic Frobenius. -/
theorem unramifiedLaurentDisc : UnramifiedLaurentDiscStatement.{u} := by
  intro k K _ _ _ _ _
  let F := LaurentSeries k
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  have hDvr := Langlands.CommutativeAlgebra.DvrCompletion.isDomain_and_isDiscreteValuationRing
    (fixedFieldIntegers F)
  have : IsDomain (Integers F) := hDvr.1
  have : IsDiscreteValuationRing (Integers F) := hDvr.2
  have : IsAdicComplete (maximalIdeal (Integers F)) (Integers F) :=
    BaseChange.Unitary.integers_isAdicComplete F
  let j := LocalField.Laurent.powerSeriesEquivIntegers k
  let i := (algebraMap 𝒪[F] (Integers F)).comp j.toRingHom
  have hj : Irreducible (j PowerSeries.X) :=
    (MulEquiv.irreducible_iff j).mpr PowerSeries.X_irreducible
  have hi : Irreducible (i PowerSeries.X) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      (maximalIdeal_eq_span_uniformizer F hj)
  let r := LocalField.Laurent.residueEquiv k
  obtain ⟨s, hsr⟩ := extendCoefficients (l := 𝓀[F]) K (Residue F) r.symm
  have hs (a : k) : residue (Integers F) (i (PowerSeries.C a)) = s (algebraMap k K a) := by
    have ha : r.symm a = residue 𝒪[F] (j (PowerSeries.C a)) := by
      apply r.injective
      rw [RingEquiv.apply_symm_apply]
      exact (LocalField.Laurent.residueEquiv_coefficientInclusion k a).symm
    rw [hsr, ha]
    rfl
  have hr (x : Integers F) : residue (Integers F) (arithmeticFrobenius F x) =
      residue (Integers F) x ^ Nat.card k := by
    rw [residue_arithmeticFrobenius, Nat.card_congr r.toEquiv]
  exact coordinates k K (Integers F) i hi s hs (arithmeticFrobenius F).toRingHom
    ((arithmeticFrobenius F).commutes (j PowerSeries.X)) hr

end Langlands.LocalGalois.Separable.UnramifiedCompletion
