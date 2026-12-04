import Langlands.Galois.Local.SeparableUnramifiedCompositum
import Langlands.Geometry.Building.TorusFiltration.TameGalois

/-! # Tame radical extensions after passage to maximal unramified fields -/

noncomputable section

open Polynomial
open scoped ValuativeRel
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable

universe u

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "K" => inertiaFixedField F
local notation "π" => ((InducedTorusShallow.baseUniformizer F : fixedFieldIntegers F) : K)

private theorem adjoin_radical {e : ℕ} (htame : ¬ ringChar 𝓀[F] ∣ e)
    {α : Ω} (hα : α ^ e = algebraMap K Ω π) :
    let M := IntermediateField.adjoin K {α}
    Module.finrank K M = e ∧ IsGalois K M ∧ IsCyclic (M ≃ₐ[K] M) := by
  have he : e ≠ 0 := fun h => htame (h ▸ dvd_zero _)
  let M := IntermediateField.adjoin K {α}
  have hInt : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  let : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hInt
  have hirr := irreducible_X_pow_sub_C_baseUniformizer F he
  have hmin : X ^ e - C π = minpoly K α :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C π he)
  have hdim : Module.finrank K M = e := by
    rw [IntermediateField.adjoin.finrank hInt, ← hmin, natDegree_X_pow_sub_C]
  let a : M := IntermediateField.AdjoinSimple.gen K α
  have ha : a ^ e = algebraMap K M π := Subtype.ext hα
  have hmina : X ^ e - C π = minpoly K a :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [ha]) (monic_X_pow_sub_C π he)
  have hadj : IntermediateField.adjoin K {a} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K a), ← hmina,
      natDegree_X_pow_sub_C, IntermediateField.finrank_top', hdim]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_inertiaFixedField F
    (isUnit_natCast_sepClosureIntegers F htame)
  have hK : (primitiveRoots e K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots (Nat.pos_of_ne_zero he)).mpr hζ⟩
  let : IsSplittingField K M (X ^ e - C π) := by
    rw [← hdim] at hK ha ⊢
    exact isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK ha hadj
  have : NeZero e := ⟨he⟩
  exact ⟨hdim, isGalois_of_isSplittingField_X_pow_sub_C hK hirr M,
    isCyclic_of_isSplittingField_X_pow_sub_C hK hirr M⟩

variable (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)

local notation "K'" => inertiaFixedField L

/-- Identify the upper maximal unramified field with the field obtained by
adjoining the original local generator to the lower maximal unramified field. -/
def inertiaFixedFieldRadicalEquiv {β : L} (hL : L = IntermediateField.adjoin F {(β : Ω)}) :
    letI := (inertiaFixedFieldMap F L j).toAlgebra
    IntermediateField.adjoin K {(β : Ω)} ≃ₐ[K] K' := by
  let := (inertiaFixedFieldMap F L j).toAlgebra
  let M := IntermediateField.adjoin K {(β : Ω)}
  let N := IntermediateField.adjoin L (K : Set Ω)
  have hfields : M.restrictScalars F = N.restrictScalars F := by
    change (IntermediateField.adjoin K {(β : Ω)}).restrictScalars F =
      (IntermediateField.adjoin L (K : Set Ω)).restrictScalars F
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_self, ← hL,
      sup_comm]
  let ρ := IntermediateField.equivOfEq hfields
  let τ := (IntermediateField.equivMap N j.toAlgHom).trans
    (IntermediateField.equivOfEq (maximalUnramifiedCompositum F L j))
  exact AlgEquiv.ofRingEquiv (f := ρ.toRingEquiv.trans τ.toRingEquiv) fun a =>
    Subtype.ext rfl

/-- A tame radical extension of local fields induces a cyclic extension of
the same degree on the maximal unramified fields. -/
def MaximalUnramifiedRadicalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
    (e : ℕ), ¬ ringChar 𝓀[F] ∣ e →
    ∀ (β : L), β ^ e = algebraMap F L (Langlands.LocalField.uniformizer F) →
    L = IntermediateField.adjoin F {(β : SeparableClosure F)} →
    ∀ (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    letI := (inertiaFixedFieldMap F L j).toAlgebra
    Module.finrank (inertiaFixedField F) (inertiaFixedField L) = e ∧
      IsGalois (inertiaFixedField F) (inertiaFixedField L) ∧
      IsCyclic (inertiaFixedField L ≃ₐ[inertiaFixedField F] inertiaFixedField L)

theorem maximalUnramifiedRadical : MaximalUnramifiedRadicalStatement.{u} := by
  intro F' _ _ _ _ L' _ _ _ _ _ e htame β hβ hL j'
  let := (inertiaFixedFieldMap F' L' j').toAlgebra
  have hβ' : (β : SeparableClosure F') ^ e =
      algebraMap (inertiaFixedField F') (SeparableClosure F')
        ((InducedTorusShallow.baseUniformizer F' : fixedFieldIntegers F') :
          inertiaFixedField F') :=
    calc (β : SeparableClosure F') ^ e = ((β ^ e : L') : SeparableClosure F') :=
          (SubmonoidClass.coe_pow β e).symm
      _ = _ := congrArg Subtype.val hβ
  obtain ⟨hdim, hG, hC⟩ := adjoin_radical F' htame hβ'
  have := hG
  have := hC
  let E := inertiaFixedFieldRadicalEquiv F' L' j' hL
  exact ⟨E.toLinearEquiv.finrank_eq.symm.trans hdim, IsGalois.of_algEquiv E,
    isCyclic_of_surjective (AlgEquiv.autCongr E).toMonoidHom (AlgEquiv.autCongr E).surjective⟩

end Langlands.Geometry.Building.MaximalUnramified
