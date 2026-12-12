import Langlands.BaseChange.Unitary.SimilitudeIntegralOrderLevel
import Langlands.BaseChange.Unitary.SimilitudeLevelCenter

/-! # Comparison of integral similitudes with the prescribed level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe r u v

/-- The order similitudes have image equal to the hyperspecial matrix level. -/
theorem similitudeIntegralOrderLevel
    {S : Type r} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    {n : ℕ} [NeZero n] (C : SimilitudeModel.{u, v} S n) (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) : SimilitudeIntegralOrderLevel C O hO := by
  let _ := C.integralMatrixAlgebra O hO
  have multiplier_mem (g : C.G) (hg : g ∈ C.K.subgroup) : (C.multiplier g).val ∈ O := by
    apply (hO _).mp
    apply (hasCompactPowers_map_iff C.scalar.toMonoidHom C.scalar_closedEmbedding _).mp
    refine (HasCompactPowers.pi_iff _).mpr fun w =>
      (HasCompactPowers.iff_mem_integers (C.unitary.localData w) _).mpr ?_
    change (C.scalar (C.multiplier g).val) w ∈ (C.unitary.localData w).Integers
    exact (Valuation.mem_integer_iff _ _).mpr (C.valuation_scalar_multiplier_le_one hg.1 w)
  change (C.integralInclusion O hO).range = C.K.subgroup
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact ⟨g.val.1.val.property, g.val.1.inv.property⟩
  · intro g hg
    let A : C.unitary.orderˣ := C.unitary.order.toSubmonoid.unitsEquivUnitsType
      ⟨C.matrixUnit g, hg⟩
    let μ : Oˣ := O.toSubmonoid.unitsEquivUnitsType
      ⟨C.multiplier g, multiplier_mem g hg, by
        change ((C.multiplier g)⁻¹ : Sˣ).val ∈ O
        rw [← map_inv]
        exact multiplier_mem g⁻¹ (C.K.subgroup.inv_mem hg)⟩
    have he : (A, μ) ∈ (C.integralAdjoint O hO).similitudes := by
      apply ((C.integralAdjoint O hO).mem_similitudes_iff _).mpr
      apply Subtype.ext
      exact (C.adjoint.mem_similitudes_iff _).mp g.property
    exact ⟨⟨(A, μ), he⟩, Subtype.ext (Prod.ext (Units.ext rfl) (Units.ext rfl))⟩

end Langlands.BaseChange.Unitary
