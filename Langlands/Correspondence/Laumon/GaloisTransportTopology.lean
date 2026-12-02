import Langlands.Correspondence.Laumon.GaloisTransportEmbedding
import Langlands.WeilDeligne.InductionAlong
import Mathlib.FieldTheory.KrullTopology

/-!
# The Galois embedding of a finite separable extension is an open embedding

Let `KY / KX` be a finite extension, `ΩX`, `ΩY` extensions of `KX`, `KY` with `ΩX / KX`
algebraic, and `τ : ΩY ≃+* ΩX` a ring isomorphism restricting to the identity of `KX`. For the
Krull topologies, the range of `galoisTransportHom τ hτ : Gal(ΩY/KY) → Gal(ΩX/KX)`,
`σ ↦ τ σ τ⁻¹`, is open, being the fixing subgroup of the finite extension `τ(KY)` of `KX`
(`range_galoisTransportHom`), and the inverse `ρ ↦ τ⁻¹ ρ τ` on the range is continuous: if `ρ`
fixes the image under `τ` of a finite extension `E` of `KY` in `ΩY`, then `τ⁻¹ ρ τ` fixes `E`.
-/

namespace Langlands.Henniart.Laumon

open InductionAlong

variable {KX KY ΩX ΩY : Type*} [Field KX] [Field KY] [Field ΩX] [Field ΩY]
  [Algebra KX KY] [Algebra KX ΩX] [Algebra KY ΩY]
  (τ : ΩY ≃+* ΩX)
  (hτ : ∀ a : KX, τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a)

/-- The field `τ(KY)` is finite over `KX` when `KY` is. -/
instance finiteDimensional_galoisTransportField [FiniteDimensional KX KY] :
    FiniteDimensional KX (galoisTransportField τ hτ) :=
  (AlgEquiv.ofInjectiveField (galoisTransportAlgHom τ hτ)).toLinearEquiv.finiteDimensional

/-- The range of `galoisTransportHom τ hτ` is open. -/
theorem isOpen_range_galoisTransportHom [FiniteDimensional KX KY] :
    IsOpen ((galoisTransportHom τ hτ).range : Set (ΩX ≃ₐ[KX] ΩX)) := by
  rw [range_galoisTransportHom]
  exact (galoisTransportField τ hτ).fixingSubgroup_isOpen

/-- The inverse of `galoisTransportHom τ hτ` on its range is `ρ ↦ τ⁻¹ ρ τ`. -/
theorem rangeInverse_galoisTransportHom_apply
    (ρ : (galoisTransportHom τ hτ).range) (y : ΩY) :
    rangeInverse (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) ρ y =
      τ.symm ((ρ : ΩX ≃ₐ[KX] ΩX) (τ y)) := by
  rw [← apply_rangeInverse (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) ρ,
    galoisTransportHom_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- The inverse of `galoisTransportHom τ hτ` on its range is continuous, when `ΩX / KX` is
algebraic. -/
theorem continuous_rangeInverse_galoisTransportHom [Algebra.IsAlgebraic KX ΩX] :
    Continuous (rangeInverse (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff KY ΩY s).mp hs
  -- `E` is generated over `KY` by finitely many elements; their images under `τ` generate a
  -- finite extension `E'` of `KX`
  obtain ⟨t, ht⟩ : E.FG := IntermediateField.fg_of_fg_toSubalgebra E
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp hE))
  let E' : IntermediateField KX ΩX :=
    IntermediateField.adjoin KX ((fun y => τ y) '' (t : Set ΩY))
  have hE' : FiniteDimensional KX E' := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmem : (Subgroup.subtype _ ⁻¹' (E'.fixingSubgroup : Set (ΩX ≃ₐ[KX] ΩX)) :
      Set (galoisTransportHom τ hτ).range) ∈ nhds 1 := by
    refine ContinuousAt.preimage_mem_nhds continuous_subtype_val.continuousAt ?_
    exact (E'.fixingSubgroup_isOpen).mem_nhds (Subgroup.one_mem _)
  refine Filter.mem_map.mpr (Filter.mem_of_superset hmem fun ρ hρ => hEs ?_)
  -- `τ⁻¹ ρ τ` fixes the generators of `E`, hence `E`
  have hgen : ∀ y ∈ (t : Set ΩY),
      rangeInverse (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ) ρ y = y := by
    intro y hy
    rw [rangeInverse_galoisTransportHom_apply]
    have : (ρ : ΩX ≃ₐ[KX] ΩX) (τ y) = τ y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ (τ y)
        (IntermediateField.subset_adjoin KX _ ⟨y, hy, rfl⟩)
    rw [this, RingEquiv.symm_apply_apply]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_
  rw [← ht] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact hgen y hy
  | algebraMap a => exact AlgEquiv.commutes _ a
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]

end Langlands.Henniart.Laumon
