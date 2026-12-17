import Langlands.Ngo.Local.DiscCoverApproximation
import Langlands.AlgebraicGeometry.DvrEquivariantApproximationProof
import Langlands.CommutativeAlgebra.MvPowerSeriesFactorial

/-! # Uniform equivariant approximation after extension of constants -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.AdicAffinePoints Langlands.GroupScheme.HomScheme.Adic

namespace Langlands.Ngo.Local

/-- A test over the truncated original disc factors through the corresponding
truncation of the entire extended disc. -/
private lemma factors_discReduction {k kv k' : Type u} [Field k] [Field kv] [Field k']
    [Algebra k kv] [Algebra k k'] {n : ℕ} {Z : Scheme.{u}}
    (z : Z ⟶ Spec (CommRingCat.of (DiscExtension k kv k')))
    (hz : FactorsModPow (Ideal.span {PowerSeries.X}) n (z ≫ discExtensionMap k kv k')) :
    ∃ g, g ≫ discReduction k kv k' (n + 1) = z := by
  obtain ⟨s, hs⟩ := hz
  let φ := algebraMap (PowerSeries kv) (DiscExtension k kv k')
  have sq := isPullback_quotientSpecMap φ (Ideal.span {PowerSeries.X}) n
  have h : ∃ g, g ≫ quotientMap ((Ideal.span {PowerSeries.X}).map φ) n = z :=
    ⟨_, sq.lift_snd s z hs⟩
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

/-- One precision works over all finite extensions of the constant field. -/
theorem discCoverApproximation : DiscCoverApproximationStatement.{u} := by
  intro k kv _ _ _ _ _ W T C w π c μ hμ a hw fw hπ fπ ha he N₁ hN₁
  let : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries kv)) (PowerSeries kv) :=
    Langlands.CommutativeAlgebra.MvPowerSeriesFactorial.isAdicComplete_maximalIdeal kv Unit
  obtain ⟨n, hn, h⟩ := DvrEquivariantApproximation.dvrEquivariantApproximation
    (PowerSeries kv) (LaurentSeries kv) W T C w π c μ hμ a hw fw hπ fπ ha he (N₁ - 1)
  rw [PowerSeries.maximalIdeal_eq_span_X] at h
  refine ⟨n + 1, by omega, ?_⟩
  intro k' _ _ _ b a' ha' heq
  refine h _ b a' ?_ ?_ ha' ?_
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  · exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  · intro Z z hz
    obtain ⟨g, hg⟩ := factors_discReduction z hz
    rw [← hg, Category.assoc, Category.assoc, heq]

end Langlands.Ngo.Local
