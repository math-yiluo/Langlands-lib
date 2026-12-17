import Langlands.Endoscopy.Weighted.LieInertiaLift
import Langlands.ClassFieldTheory.Local.Cohomology
import Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof
import Langlands.LocalFactor.Ramification.FixedSubringValuation
import Langlands.LocalFactor.Ramification.Herbrand.CosetDepth

/-! # Correcting a cocycle column by a norm in a totally ramified extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Ramification IsLocalRing IsDiscreteValuationRing
open ClassFieldTheory.Local groupCohomology

universe u

/-- In a discrete valuation ring with finite residue field, every nonzero
invariant is associated to a norm if the group acts through inertia. -/
theorem inertia_associated_norm {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    {H : Type*} [Group H] [Fintype H] [MulSemiringAction H R] [FaithfulSMul H R]
    (hi : lowerGroup R H 0 = ⊤) (x : R) (hx : x ≠ 0) (hf : ∀ h : H, h • x = x) :
    ∃ y : R, y ≠ 0 ∧ Associated (∏ h : H, h • y) x := by
  let S := FixedPoints.subring R H
  have : IsDiscreteValuationRing S := isDiscreteValuationRing_fixedSubring
  have : (maximalIdeal R).LiesOver (maximalIdeal S) := ⟨maximalIdeal_fixedSubring_eq_comap⟩
  have : Algebra.IsSeparable (S ⧸ maximalIdeal S) (R ⧸ maximalIdeal R) := by
    let := Ideal.Quotient.field (maximalIdeal S)
    let := Ideal.Quotient.field (maximalIdeal R)
    have : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
    have : Finite (S ⧸ maximalIdeal S) := Finite.of_injective
      (algebraMap (S ⧸ maximalIdeal S) (R ⧸ maximalIdeal R)) (RingHom.injective _)
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  let z : S := ⟨x, hf⟩
  have hz : z ≠ 0 := fun he => hx (congrArg Subtype.val he)
  obtain ⟨n, hn⟩ := FixedSubring.exists_addVal_eq_natCast hz
  obtain ⟨π, hπ⟩ := exists_irreducible R
  refine ⟨π ^ n, pow_ne_zero n hπ.ne_zero, (addVal_eq_iff_associated _ _).mp ?_⟩
  have hv : addVal R x = lowerGroupCard R H 0 * addVal S z :=
    addVal_coe_eq_lowerGroupCard_zero_mul_addVal_fixedPoints z
  rw [hv, hn, lowerGroupCard, hi, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H).toEquiv,
    Nat.card_eq_fintype_card, CosetDepth.addVal_finset_prod]
  simp only [addVal_smul, hπ.addVal_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F E : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [Field E]
  [Algebra F E] (T : LocalField.TopologicalData F E)

/-- The actual unit group of the integer ring, as an additive subgroup of the
coefficient module used for the local fundamental class. -/
def inertiaUnits : AddSubgroup (unitsRepresentation F E) :=
  (Units.map T.Integers.subtype.toMonoidHom).toAdditive.range

theorem inertiaUnits_stable (g : E ≃ₐ[F] E) (z : unitsRepresentation F E)
    (hz : z ∈ inertiaUnits T) : (unitsRepresentation F E).ρ g z ∈ inertiaUnits T := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨Additive.ofMul (Units.map (Ramification.Local.integerAutomorphism T F g).toMonoidHom
    x.toMul), by apply Additive.toMul.injective; apply Units.ext; rfl⟩

open Ramification.Local

variable [Fintype (inertia T F)]

private theorem inertia_unit_integral (z : unitsRepresentation F E)
    (hf : ∀ h : inertia T F, (unitsRepresentation F E).ρ h.val z = z)
    (hz : (Additive.toMul (show Additive Eˣ from z)).val ∈ T.Integers) :
    ∃ u : unitsRepresentation F E, z - (∑ h : inertia T F, (unitsRepresentation F E).ρ h.val u)
      ∈ inertiaUnits T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := inertiaIntegerAction T F
  have : IsDiscreteValuationRing T.Integers := inferInstance
  have : Finite T.ResidueField :=
    inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation E).integer))
  have := inertiaIntegerAction_faithfulSMul T F
  have hi : lowerGroup T.Integers (inertia T F) 0 = ⊤ := inertiaLowerGroup_zero T F
  let x : T.Integers := ⟨(Additive.toMul (show Additive Eˣ from z)).val, hz⟩
  have hx : x ≠ 0 := fun h => (Additive.toMul (show Additive Eˣ from z)).ne_zero (congrArg Subtype.val h)
  have he (h : inertia T F) : h • x = x :=
    Subtype.ext (congrArg (fun w : Additive Eˣ => w.toMul.val) (hf h))
  obtain ⟨y, hy, e, he'⟩ := inertia_associated_norm hi x hx he
  let v := Units.mk0 (y : E) (fun h => hy (Subtype.ext h))
  refine ⟨Additive.ofMul v, Additive.ofMul e, ?_⟩
  apply Additive.toMul.injective
  change Units.map T.Integers.subtype.toMonoidHom e = (Additive.toMul (show Additive Eˣ from z)) /
    (∑ h : inertia T F, Additive.ofMul (h.val • v)).toMul
  rw [toMul_sum, eq_div_iff_mul_eq'']
  apply Units.ext
  rw [Units.val_mul, Units.coe_prod]
  have hn := congrArg T.Integers.subtype he'
  rw [map_mul, map_prod] at hn
  exact hn

theorem inertia_unit_correction (z : unitsRepresentation F E)
    (hf : ∀ h : inertia T F, (unitsRepresentation F E).ρ h.val z = z) :
    ∃ u : unitsRepresentation F E, z - (∑ h : inertia T F, (unitsRepresentation F E).ρ h.val u)
      ∈ inertiaUnits T := by
  let := T.valuativeRel
  rcases (ValuativeRel.valuation E).valuationSubring.mem_or_inv_mem (Additive.toMul (show Additive Eˣ from z)).val with h | h
  · exact inertia_unit_integral T z hf h
  · obtain ⟨v, hv⟩ := inertia_unit_integral T (-z)
      (fun g => by rw [map_neg, hf]) (by
        change (↑((Additive.toMul (show Additive Eˣ from z))⁻¹) : E) ∈ T.Integers
        rw [Units.val_inv_eq_inv_val]
        exact h)
    refine ⟨-v, ?_⟩
    simp only [map_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    simpa only [neg_sub, sub_neg_eq_add, add_comm] using (inertiaUnits T).neg_mem hv

/-- One common correction suffices for every left coset of actual inertia. -/
theorem exists_inertiaColumn_unit (a : cocycles₂ (unitsRepresentation F E))
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ inertia T F) :
    ∃ u : unitsRepresentation F E, (∑ t : inertia T F,
      inertiaColumn (unitsRepresentation F E) a σ u t.val) ∈ inertiaUnits T := by
  obtain ⟨u, hu⟩ := inertia_unit_correction T _
    (inertiaColumn_fixed (unitsRepresentation F E) a σ (inertia T F) hσ 0)
  refine ⟨u, ?_⟩
  simp only [inertiaColumn, map_zero, sub_zero, Finset.sum_sub_distrib] at hu ⊢
  exact hu

end Langlands.Endoscopy.Weighted
