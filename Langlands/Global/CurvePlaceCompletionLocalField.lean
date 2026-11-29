import Langlands.Global.FunctionFieldAdelesLocallyCompactProof
import Mathlib.NumberTheory.LocalField.Basic

/-! # The completion at a curve place as a nonarchimedean local field

The completion `curvePlaceCompletion v` at an actual place `v` of `F` carries Mathlib's
valuative relation on `HeightOneSpectrum.adicCompletion`, which is the relation induced by
its adic valuation `Valued.v`. This file identifies the adic integer ring
`curvePlaceCompletionIntegers v` with the intrinsic integer ring `𝒪[curvePlaceCompletion v]`
of that relation, the original residue field `v.ResidueField` with the intrinsic residue
field `𝓀[curvePlaceCompletion v]`, and proves that the completion is a nonarchimedean local
field when `F` is a function field over a finite field `k`.
-/

noncomputable section

universe u

open IsDedekindDomain ValuativeRel
open scoped WithZero

namespace Langlands.Global

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (v : AlgebraicCurve.Place k F)

/-- The valuative relation of the completion is the relation induced by its adic valuation. -/
theorem curvePlaceCompletion_valuativeRel_eq :
    (inferInstance : ValuativeRel (curvePlaceCompletion v)) =
      ValuativeRel.ofValuation (Valued.v : Valuation (curvePlaceCompletion v) ℤᵐ⁰) :=
  rfl

/-- `x ≤ᵥ y` in the completion means `Valued.v x ≤ Valued.v y` for the adic valuation. -/
theorem curvePlaceCompletion_vle_iff (x y : curvePlaceCompletion v) :
    x ≤ᵥ y ↔ Valued.v x ≤ Valued.v y :=
  Iff.rfl

/-- The adic valuation of the completion is compatible with its valuative relation. -/
instance curvePlaceCompletion_valued_compatible :
    (Valued.v : Valuation (curvePlaceCompletion v) ℤᵐ⁰).Compatible :=
  ⟨fun _ _ => Iff.rfl⟩

theorem mem_curvePlaceCompletionIntegers_iff_mem_integer (x : curvePlaceCompletion v) :
    x ∈ curvePlaceCompletionIntegers v ↔ x ∈ 𝒪[curvePlaceCompletion v] := by
  change Valued.v x ≤ 1 ↔ valuation (curvePlaceCompletion v) x ≤ 1
  rw [← (Valued.v : Valuation (curvePlaceCompletion v) ℤᵐ⁰).vle_one_iff,
    (valuation (curvePlaceCompletion v)).vle_one_iff]

/-- The adic and intrinsic integer rings are the same subring of the completion. -/
theorem curvePlaceCompletionIntegers_toSubring_eq :
    (curvePlaceCompletionIntegers v).toSubring = 𝒪[curvePlaceCompletion v] :=
  Subring.ext (mem_curvePlaceCompletionIntegers_iff_mem_integer v)

/-- The identification of the adic and intrinsic integer rings, which is the identity on
elements of the completion. -/
def curvePlaceCompletionIntegerEquiv :
    curvePlaceCompletionIntegers v ≃+* 𝒪[curvePlaceCompletion v] :=
  RingEquiv.subringCongr (curvePlaceCompletionIntegers_toSubring_eq v)

@[simp]
theorem curvePlaceCompletionIntegerEquiv_coe (x : curvePlaceCompletionIntegers v) :
    (curvePlaceCompletionIntegerEquiv v x : curvePlaceCompletion v) = x :=
  rfl

@[simp]
theorem curvePlaceCompletionIntegerEquiv_symm_coe (x : 𝒪[curvePlaceCompletion v]) :
    ((curvePlaceCompletionIntegerEquiv v).symm x : curvePlaceCompletion v) = x :=
  rfl

/-- The original integers of the place map to the intrinsic integers of the completion. -/
def curvePlaceValuativeIntegersMap : v.toValuationSubring →+* 𝒪[curvePlaceCompletion v] :=
  (curvePlaceCompletionIntegerEquiv v).toRingHom.comp (curvePlaceIntegersMap v)

@[simp]
theorem curvePlaceValuativeIntegersMap_coe (a : v.toValuationSubring) :
    (curvePlaceValuativeIntegersMap v a : curvePlaceCompletion v) =
      algebraMap F (curvePlaceCompletion v) (a : F) :=
  rfl

/-- The original residue field of the place is the intrinsic residue field of the
completion. -/
def curvePlaceValuativeResidueEquiv : v.ResidueField ≃+* 𝓀[curvePlaceCompletion v] :=
  (curvePlaceCompletionResidueEquiv v).trans
    (IsLocalRing.ResidueField.mapEquiv (curvePlaceCompletionIntegerEquiv v))

/-- The residue identification sends the reduction of an original integer to the reduction
of its image in the intrinsic integer ring. -/
@[simp]
theorem curvePlaceValuativeResidueEquiv_residue (a : v.toValuationSubring) :
    curvePlaceValuativeResidueEquiv v (IsLocalRing.residue v.toValuationSubring a) =
      IsLocalRing.residue 𝒪[curvePlaceCompletion v] (curvePlaceValuativeIntegersMap v a) :=
  rfl

theorem curvePlaceValuativeResidueEquiv_comp_residue :
    (curvePlaceValuativeResidueEquiv v : v.ResidueField →+* 𝓀[curvePlaceCompletion v]).comp
        (IsLocalRing.residue v.toValuationSubring) =
      (IsLocalRing.residue 𝒪[curvePlaceCompletion v]).comp (curvePlaceValuativeIntegersMap v) :=
  RingHom.ext (curvePlaceValuativeResidueEquiv_residue v)

/-- The intrinsic residue field has the cardinality of the original residue field. -/
theorem curvePlaceValuativeResidue_natCard :
    Nat.card 𝓀[curvePlaceCompletion v] = Nat.card v.ResidueField :=
  (Nat.card_congr (curvePlaceValuativeResidueEquiv v).toEquiv).symm

/-- The adic valuation of the completion is nontrivial. -/
theorem curvePlaceCompletion_valuativeRel_isNontrivial :
    ValuativeRel.IsNontrivial (curvePlaceCompletion v) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (curvePlaceCompletion v) ℤᵐ⁰)).mpr inferInstance

/-- The completion at any actual place of a function field over a finite field is a
nonarchimedean local field for the valuative relation of its adic valuation and its
completion topology. -/
instance curvePlaceCompletion_isNonarchimedeanLocalField [Finite k]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] :
    IsNonarchimedeanLocalField (curvePlaceCompletion v) where
  toIsValuativeTopology := inferInstance
  toLocallyCompactSpace := curvePlaceCompletion_locallyCompactSpace k F v
  toIsNontrivial := curvePlaceCompletion_valuativeRel_isNontrivial v

end Langlands.Global
