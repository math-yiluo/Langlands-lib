import Langlands.LocalField.RelativeIdealPowers
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.NormTrace

/-!
# Integers of an unramified extension of p-adic fields

For a finite extension `E/F` of p-adic fields with given local-field realizations `T` of `F`
and `S` of `E`:

* the integers of `E` have a basis over the integers of `F`, which is an `F`-basis of `E`
  characterizing the integers of `E` by integral coordinates (`exists_integralBasis`);
* if `E/F` is unramified (equal absolute ramification indices), a uniformizer of `F` is a
  uniformizer of `E` (`irreducible_relativeIntegerMap`), and the residue field of `E` has
  `q_F ^ [E : F]` elements (`residueCardinality_eq_pow_finrank`).
-/

noncomputable section

namespace Langlands.PadicField.TopologicalData

open IsLocalRing IsDiscreteValuationRing

universe u v

variable {p : ℕ} [Fact p.Prime]
  {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  (T : F.TopologicalData) (S : E.TopologicalData)

/-- **Integral basis.** There is an `F`-basis of `E` such that an element of `E` is integral
exactly when its coordinates are integral. -/
theorem exists_integralBasis [FiniteDimensional F.Carrier E.Carrier] :
    ∃ b : Module.Basis (Fin (Module.finrank F.Carrier E.Carrier)) F.Carrier E.Carrier,
      ∀ x : E.Carrier, x ∈ S.Integers ↔ ∀ i, b.repr x i ∈ T.Integers := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := S.topology
  let := S.valuativeRel
  let := S.localField
  let A := (ValuativeRel.valuation (Padic p)).integer
  let := T.integerAlgebra
  let := S.integerAlgebra
  let := relativeIntegerAlgebra T S
  let := relativeIntegerFieldAlgebra (E := E) T
  let := Algebra.compHom E.Carrier (algebraMap A (Padic p))
  have : IsScalarTower T.Integers F.Carrier E.Carrier := relativeIntegerFieldTower (E := E) T
  have : IsScalarTower T.Integers S.Integers E.Carrier := relativeIntegerTower T S
  have : IsScalarTower A T.Integers S.Integers := relativeBaseIntegerTower T S
  have : IsScalarTower A T.Integers E.Carrier := IsScalarTower.of_algebraMap_eq fun x => by
    exact IsScalarTower.algebraMap_apply (Padic p) F.Carrier E.Carrier x.val
  have := T.integers_finite
  have := S.integers_finite
  have : Algebra.IsIntegral A T.Integers := Algebra.IsIntegral.of_finite A T.Integers
  have : Module.Finite T.Integers S.Integers :=
    Module.Finite.of_restrictScalars_finite A T.Integers S.Integers
  have : Module.IsTorsionFree T.Integers S.Integers :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro x y hxy
      apply Subtype.ext
      apply (algebraMap F.Carrier E.Carrier).injective
      exact congrArg Subtype.val hxy)
  have : Module.Free T.Integers S.Integers := inferInstance
  have := S.integers_isIntegralClosure
  have : IsIntegralClosure S.Integers T.Integers E.Carrier :=
    IsIntegralClosure.tower_top (R := A)
  have := IsIntegralClosure.isLocalization T.Integers F.Carrier E.Carrier S.Integers
  let c := Module.Free.chooseBasis T.Integers S.Integers
  let b₀ : Module.Basis _ F.Carrier E.Carrier :=
    c.localizationLocalization F.Carrier (nonZeroDivisors T.Integers) E.Carrier
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex T.Integers S.Integers) =
      Module.finrank F.Carrier E.Carrier := (Module.finrank_eq_card_basis b₀).symm
  let b := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨b, fun x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  · have hxe : x = algebraMap S.Integers E.Carrier ⟨x, hx⟩ := rfl
    rw [Module.Basis.repr_reindex_apply, hxe,
      Module.Basis.localizationLocalization_repr_algebraMap]
    exact (c.repr ⟨x, hx⟩ _).property
  · rw [← b.sum_repr x]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    refine Subring.mul_mem _ ((relative_mem_integers_iff T S _).2 (hx i)) ?_
    rw [Module.Basis.reindex_apply, Module.Basis.localizationLocalization_apply]
    exact (c _).property

/-- **Unramified extensions.** If `E/F` has the same absolute ramification index as `F`,
then a uniformizer of `F` is a uniformizer of `E`. -/
theorem irreducible_relativeIntegerMap (he : T.ramificationIndex = S.ramificationIndex)
    {ϖ : T.Integers} (hϖ : Irreducible ϖ) : Irreducible (relativeIntegerMap T S ϖ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := S.topology
  let := S.valuativeRel
  let := S.localField
  have h := map_maximalIdeal_of_ramificationIndex_eq_mul T S 1 (by rw [he, one_mul])
  rw [pow_one, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at h
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  exact h.symm

/-- **Residue degree.** In an unramified extension the residue field of `E` has
`q_F ^ [E : F]` elements. -/
theorem residueCardinality_eq_pow_finrank [FiniteDimensional F.Carrier E.Carrier]
    (he : T.ramificationIndex = S.ramificationIndex) :
    S.residueCardinality = T.residueCardinality ^ Module.finrank F.Carrier E.Carrier := by
  have hT := T.ramificationIndex_mul_residueDegree
  have hS := S.ramificationIndex_mul_residueDegree
  have htower := Module.finrank_mul_finrank (Padic p) F.Carrier E.Carrier
  have hdeg : S.residueDegree = T.residueDegree * Module.finrank F.Carrier E.Carrier := by
    apply Nat.eq_of_mul_eq_mul_left T.ramificationIndex_pos
    rw [← mul_assoc, hT, htower, ← hS, he]
  rw [S.residueCardinality_eq_pow, T.residueCardinality_eq_pow, hdeg, pow_mul]

end Langlands.PadicField.TopologicalData
