import Langlands.AlgebraicGeometry.FirstOrderLiftsRelativeDimension
import Langlands.AbelianScheme.PolarizedFiniteLevel.IntegralLiftChangeOfReduction
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Artinian.Module

/-! # The Artinian base rings and quotient maps for the split tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.FirstOrderLifts

variable (κ : Type u) [Field κ]

local notation "R[" n "]" => TrivSqZeroExt κ (Fin n → κ)
local notation "J[" n "]" => TrivSqZeroExt.kerIdeal κ (Fin n → κ)

instance isLocalRing_trivSqZeroExt (n : ℕ) : IsLocalRing R[n] := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  have ha₀ : a.fst = 0 := by
    simpa [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] using ha
  have hb₀ : b.fst = 0 := by
    simpa [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] using hb
  simp [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst, ha₀, hb₀]

instance isArtinianRing_trivSqZeroExt (n : ℕ) : IsArtinianRing R[n] := by
  let : Module.Finite κ R[n] := inferInstanceAs (Module.Finite κ (κ × (Fin n → κ)))
  let : IsScalarTower κ R[n] R[n] := ⟨fun a b c => by ext <;> simp <;> ring⟩
  exact IsArtinianRing.of_finite κ _

theorem maximalIdeal_trivSqZeroExt (n : ℕ) : IsLocalRing.maximalIdeal R[n] = J[n] := by
  ext r
  change r ∈ nonunits R[n] ↔ r ∈ RingHom.ker (fstMap κ n).hom
  simp [mem_nonunits_iff, RingHom.mem_ker, TrivSqZeroExt.isUnit_iff_isUnit_fst]

theorem kerIdeal_mul_self (n : ℕ) : J[n] * J[n] = ⊥ := by
  simpa only [pow_two] using TrivSqZeroExt.kerIdeal_sq κ (Fin n → κ)

theorem maximalIdeal_mul_kerIdeal (n : ℕ) : IsLocalRing.maximalIdeal R[n] * J[n] = ⊥ := by
  rw [maximalIdeal_trivSqZeroExt, kerIdeal_mul_self]

theorem fstMap_surjective (n : ℕ) : Function.Surjective (fstMap κ n).hom :=
  fun r => ⟨TrivSqZeroExt.inl r, rfl⟩

/-- The quotient by the square-zero ideal is the actual residue field. -/
def coefficientResidueRingEquiv (n : ℕ) : (R[n] ⧸ J[n]) ≃+* κ :=
  (fstMap κ n).hom.quotientKerEquivOfSurjective (fstMap_surjective κ n)

@[simp] theorem coefficientResidueRingEquiv_mk (n : ℕ) (r : R[n]) :
    coefficientResidueRingEquiv κ n (Ideal.Quotient.mk J[n] r) = r.fst := rfl

@[simp] theorem coefficientResidueRingEquiv_symm_apply (n : ℕ) (a : κ) :
    (coefficientResidueRingEquiv κ n).symm a = Ideal.Quotient.mk J[n] (TrivSqZeroExt.inl a) := by
  apply (coefficientResidueRingEquiv κ n).injective
  simp

instance coefficientQuotient_isLocalRing (n : ℕ) : IsLocalRing (R[n] ⧸ J[n]) :=
  (coefficientResidueRingEquiv κ n).symm.isLocalRing

/-- The scheme comparison of the quotient presentation and the split residue
presentation. -/
def coefficientResidueSchemeIso (n : ℕ) :
    Spec (CommRingCat.of (R[n] ⧸ J[n])) ≅ Spec (CommRingCat.of κ) :=
  quotientPresentationIso (fstMap κ n).hom (fstMap_surjective κ n)

theorem coefficientResidueSchemeIso_comp (n : ℕ) :
    (coefficientResidueSchemeIso κ n).hom ≫ Spec.map (fstMap κ n) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J[n])) :=
  quotientPresentationIso_comp (fstMap κ n).hom (fstMap_surjective κ n)

theorem coefficientPoint_comp_constant (n : ℕ) :
    Spec.map (fstMap κ n) ≫ Spec.map (constMap κ n) = 𝟙 (Spec (.of κ)) := by
  rw [← Spec.map_comp, constMap_fstMap, Spec.map_id]

instance coefficientConstant_surjective (n : ℕ) : Surjective (Spec.map (constMap κ n)) :=
  ⟨fun x => ⟨Spec.map (fstMap κ n) x,
    congrArg (fun f : Spec (.of κ) ⟶ Spec (.of κ) => f x) (coefficientPoint_comp_constant κ n)⟩⟩

theorem coefficientQuotient_comp_constant (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J[n])) ≫ Spec.map (constMap κ n) =
      (coefficientResidueSchemeIso κ n).hom := by
  rw [← coefficientResidueSchemeIso_comp, Category.assoc, coefficientPoint_comp_constant, Category.comp_id]

instance coefficientScalarTower_rat [Algebra ℚ κ] (n : ℕ) : IsScalarTower ℚ κ R[n] :=
  IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := κ) (A := R[n]) (Subsingleton.elim _ _)

variable {κ} {n m : ℕ} (φ : (Fin n → κ) →ₗ[κ] (Fin m → κ))

/-- An arbitrary linear coefficient map gives the specified algebra structure
on the new test ring. -/
abbrev coefficientAlgebra : Algebra R[n] R[m] :=
  (TrivSqZeroExt.map φ).toRingHom.toAlgebra

theorem coefficientAlgebra_tower :
    letI := coefficientAlgebra φ
    IsScalarTower κ R[n] R[m] := by
  let := coefficientAlgebra φ
  exact IsScalarTower.of_algebraMap_eq (fun r => ((TrivSqZeroExt.map φ).commutes r).symm)

theorem coefficientAlgebra_tower_rat [Algebra ℚ κ] :
    letI := coefficientAlgebra φ
    IsScalarTower ℚ R[n] R[m] :=
  letI := coefficientAlgebra φ
  IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := R[n]) (A := R[m]) (Subsingleton.elim _ _)

theorem coefficientAlgebra_preservesIdeal :
    letI := coefficientAlgebra φ
    J[n] ≤ J[m].comap (algebraMap R[n] R[m]) := by
  let := coefficientAlgebra φ
  intro r hr
  change r.fst = 0 at hr
  change (TrivSqZeroExt.map φ r).fst = 0
  rwa [TrivSqZeroExt.fst_map]

/-- The coefficient map induces the identity on the common residue field. -/
theorem coefficientQuotientMap_commutes :
    letI := coefficientAlgebra φ
    let h := coefficientAlgebra_preservesIdeal φ
    let f := Ideal.quotientMap J[m] (algebraMap R[n] R[m]) h
    f.comp (coefficientResidueRingEquiv κ n).symm.toRingHom =
      (coefficientResidueRingEquiv κ m).symm.toRingHom := by
  let := coefficientAlgebra φ
  apply RingHom.ext
  intro r
  change (Ideal.quotientMap J[m] (algebraMap R[n] R[m]) (coefficientAlgebra_preservesIdeal φ))
      ((coefficientResidueRingEquiv κ n).symm r) = (coefficientResidueRingEquiv κ m).symm r
  rw [coefficientResidueRingEquiv_symm_apply, coefficientResidueRingEquiv_symm_apply,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk J[m]) ((TrivSqZeroExt.map φ).commutes r)

end Langlands.AlgebraicGeometry.FirstOrderLifts
