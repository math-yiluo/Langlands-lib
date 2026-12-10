import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.LisseReductionStalk
import Langlands.Cohomology.DivisibleSystem.PowerReductionDivisible
import Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGeneration
import Langlands.Cohomology.DivisibleSystem.HarrisLatticeLimit
import Langlands.Cohomology.EtaleFiniteness.ProperProof

/-!
# Finite dimensionality of λ-adic cohomology of lisse reduction systems

This file proves `CohomologyFiniteDimensionalStatement` (Deligne, SGA 4½, *Rapport sur la formule
des traces*, 2.10–2.11): for a proper separated scheme `X` of finite type over an algebraic closure
of a finite field and a lisse reduction system `S` on `X` with coefficients in a complete discrete
valuation ring `𝒪` of characteristic zero with finite residue field, `K ⊗_𝒪 lim_n H^i(X_ét, S_n)`
is finite-dimensional over the fraction field `K`.

Writing `ℓ = u ϖ ^ e` with `ϖ` a uniformizer, the lisse system is a `ϖ`-power cokernel system
with flat levels (`LisseReductionStalk`), so the interpolated system read off at the multiples of
`e` is an `ℓ`-divisible system with the same limit cohomology
(`PowerReductionDivisible.towerDivisibleSystem`, `PowerReductionDivisible.towerLimitIso`). Its
stages have finite cohomology by `properEtaleFiniteness`, so its limit cohomology is a finite
`𝒪`-module by `DivisibleSystem.etaleAdicFiniteGenerationStatement` (Milne, *Étale Cohomology*,
Chapter V, Lemma 1.11).
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Cohomology Langlands.Cohomology.PowerReductionDivisible

/-- SGA 4½, *Rapport*, 2.10–2.11: for a proper scheme over an algebraic closure of a finite
field and a lisse reduction system with coefficients in a complete discrete valuation ring `𝒪`
of characteristic zero with finite residue field, `K ⊗_𝒪 lim_n H^i(X_ét, S_n)` is
finite-dimensional over the fraction field `K`. -/
theorem cohomologyFiniteDimensionalStatement : CohomologyFiniteDimensionalStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ _ X _ S i
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  -- A uniformizer, and `ℓ` as a unit times a positive power of it.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hm : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hℓ0 : (ℓ : 𝒪) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, hℓ]
    exact ringChar.Nat.cast_ringChar
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hℓ0 hϖ
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact absurd (associated_one_iff_isUnit.mp (by simpa using he))
        (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hℓm))
    · exact h
  have : IsAdicComplete (Ideal.span {(ℓ : 𝒪)}) 𝒪 :=
    DivisibleSystem.isAdicComplete_of_le_of_pow_le (J := IsLocalRing.maximalIdeal 𝒪)
      (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hℓm) (k := e)
      (by rw [hm, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton.2 he.symm])
      inferInstance
  -- The lisse system is a `ϖ`-power cokernel system with flat levels.
  have hS : EtaleFrobeniusCorrespondenceLefschetz.IsLisseReductionSystem S.obj := S.property
  have hL := LisseReductionStalk.isPowerCokernelSystem hS hm
  let T := towerDivisibleSystem ϖ S.obj hL
    (fun k α β w hαβ => LisseReductionStalk.exact_pow_smul hS hm hϖ0 k α β w hαβ) ℓ e he
  -- The stages of the `ℓ`-divisible tower have finite cohomology.
  have hfin : ∀ m q : ℕ, Finite ((EtaleDerivedSections.cohomology X.base.left 𝒪 q).obj (T.obj m)) := by
    intro m q
    change Finite ((EtaleDerivedSections.cohomology X.base.left 𝒪 q).obj
      ((PowerReductionRefinement.refinedPowerSystem ϖ S.obj).obj (op (e * m))))
    have : (EtaleDerivedSections.cohomology X.base.left 𝒪 q).Additive := by
      unfold EtaleDerivedSections.cohomology
      infer_instance
    rcases refinedPowerSystem_obj_cases ϖ S.obj hL (e * m) with hz | ⟨k', ⟨φ⟩⟩
    · have hz' := Functor.map_isZero (EtaleDerivedSections.cohomology X.base.left 𝒪 q) hz
      have : Subsingleton ((EtaleDerivedSections.cohomology X.base.left 𝒪 q).obj
          ((PowerReductionRefinement.refinedPowerSystem ϖ S.obj).obj (op (e * m)))) :=
        ModuleCat.isZero_iff_subsingleton.mp hz'
      exact Finite.of_subsingleton
    · have h := properEtaleFiniteness X.base.hom 𝒪 (S.obj.obj (op k'))
        (LisseReductionStalk.isFiniteLocallyConstant hS k') q
      exact Finite.of_equiv _
        ((EtaleDerivedSections.cohomology X.base.left 𝒪 q).mapIso φ).toLinearEquiv.symm.toEquiv
  -- Finite generation of the limit cohomology of the tower, transported to `S`.
  let := HasDerivedCategory.standard (EtaleDerivedSections.ModuleSheaf X.base.left 𝒪)
  let := HasDerivedCategory.standard (ModuleCat.{u} 𝒪)
  have hgen := (DivisibleSystem.etaleAdicFiniteGenerationStatement X.base.left 𝒪 ℓ T hfin).1 i
  have hfinite : Module.Finite 𝒪
      (limit (tower ϖ S.obj e ⋙ EtaleDerivedSections.cohomology X.base.left 𝒪 i) :
        ModuleCat.{u} 𝒪) := hgen.2
  have : Module.Finite 𝒪 (limit (S.obj ⋙ EtaleDerivedSections.cohomology X.base.left 𝒪 i) :
      ModuleCat.{u} 𝒪) :=
    Module.Finite.equiv
      (towerLimitIso ϖ S.obj hL he0 (EtaleDerivedSections.cohomology X.base.left 𝒪 i)).toLinearEquiv.symm
  infer_instance

end Langlands.Geometry.LambdaAdicRealization
