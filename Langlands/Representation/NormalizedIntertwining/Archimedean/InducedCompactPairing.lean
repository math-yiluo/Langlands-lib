import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic

/-! # The compact integral pairing of induced modules -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π π' : Blocks F B} {s t : Fin B.length → ℂ}

private theorem compactRestriction_right (f : inducedKFinite π s)
    (q : Matrix.unitaryGroup (Fin N) F) (k : unitaryCompact F N) :
    compactRestriction (inducedRep π s q f) k =
      compactRestriction f (k * ⟨Unitary.toUnits q, q.property⟩) := by
  funext m
  change (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val * Unitary.toUnits q) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * (k.val * Unitary.toUnits q))
  rw [mul_assoc (B.leviEmbedding F m)]

variable [MeasurableSpace (unitaryCompact F N)] [OpensMeasurableSpace (unitaryCompact F N)]
  (μ : Measure (unitaryCompact F N)) [IsFiniteMeasureOnCompacts μ]
  (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)

/-- The integral over the maximal compact of the sesquilinear pairing of the Levi slices. -/
def inducedCompactPairing : inducedKFinite π s →ₗ⋆[ℂ] inducedKFinite π' t →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g => ∫ k, H (compactRestriction f k) (compactRestriction g k) ∂μ
      map_add' := fun g h => by
        simp only [map_add, Pi.add_apply]
        exact integral_add (integrable_slice_pairing μ H f g) (integrable_slice_pairing μ H f h)
      map_smul' := fun c g => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply]
    exact integral_add (integrable_slice_pairing μ H f h) (integrable_slice_pairing μ H g h)
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      map_smulₛₗ, smul_eq_mul]
    exact integral_const_mul (starRingEnd ℂ c) _

@[simp]
theorem inducedCompactPairing_apply (f : inducedKFinite π s) (g : inducedKFinite π' t) :
    inducedCompactPairing μ H f g = ∫ k, H (compactRestriction f k) (compactRestriction g k) ∂μ :=
  rfl

/-- The compact integral pairing is invariant under the diagonal action of the maximal compact. -/
theorem inducedCompactPairing_compact [MeasurableMul (unitaryCompact F N)] [μ.IsMulRightInvariant]
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) (g : inducedKFinite π' t) :
    inducedCompactPairing μ H (inducedRep π s q f) (inducedRep π' t q g) =
      inducedCompactPairing μ H f g := by
  simp only [inducedCompactPairing_apply, compactRestriction_right]
  exact integral_mul_right_eq_self (μ := μ)
    (fun k : unitaryCompact F N => H (compactRestriction f k) (compactRestriction g k))
    ⟨Unitary.toUnits q, q.property⟩

end Langlands.NormalizedIntertwining.Archimedean
