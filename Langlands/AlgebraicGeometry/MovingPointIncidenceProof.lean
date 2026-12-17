import Langlands.AlgebraicGeometry.ConfigurationFieldProof
import Langlands.AlgebraicGeometry.BlockCoheight
import Langlands.AlgebraicGeometry.FlatCodimensionProof

/-! # Codimension from simultaneous evaluation at moving points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- Each block contributes one more than its prescribed defect. The extra terms
pay for the possible coheight increase on descending the marked points. -/
theorem movingPointIncidence : MovingPointIncidenceStatement.{u, v} := by
  intro B X A f _ a _ Ω _ _ b n x d hx hbase heval
  obtain ⟨K, hK, hKalg, φ, t, y, ht, hy, hyt, hyx, hproj⟩ :=
    configurationField.{max u v} B X A f a Ω (b ≫ a) n x hx hbase
  obtain ⟨J, e, he, hlocal⟩ := heval K φ t y ht.symm hy hyt hyx
  let z := pullback.lift b (Spec.map (CommRingCat.ofHom φ)) ht.symm (IsLocalRing.closedPoint Ω)
  have hz : pullback.fst a t z = b (IsLocalRing.closedPoint Ω) := by
    exact congrArg (fun g : Spec (.of Ω) ⟶ A => g (IsLocalRing.closedPoint Ω))
      (pullback.lift_fst b (Spec.map (CommRingCat.ofHom φ)) ht.symm)
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp
  calc
    ((∑ i, d i : ℕ) : ℕ∞) + n = ∑ i, ((d i : ℕ∞) + 1) := by
      simp [Finset.sum_add_distrib]
    _ ≤ ∑ i, coheight (blockProjection K J i (e z)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ coheight (e z) := blockCoheight.{u, v} K J n (e z)
    _ ≤ coheight z := coheight_apply_le_of_flat e z
    _ ≤ coheight (pullback.fst a t z) + n := hproj z
    _ = coheight (b (IsLocalRing.closedPoint Ω)) + n := by rw [hz]

end Langlands.AlgebraicGeometry
