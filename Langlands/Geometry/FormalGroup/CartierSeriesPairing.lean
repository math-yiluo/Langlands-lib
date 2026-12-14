import Langlands.Geometry.FormalGroup.CartierSeriesBidual

/-! # The perfect covector pairing induced by the diagonal series -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism GroupScheme.Cartier.FiniteDual
open CartierSeries WittCovector
attribute [local instance] coordinateCharP coordCocomm coordFinite
open private ComparisonPoints.transport from Langlands.Geometry.FormalGroup.CartierComparisonPoints
open private onto from Langlands.Geometry.FormalGroup.CartierPairingReductionProof
open private moduleTorsion from Langlands.Geometry.FormalGroup.CartierPairingBidual

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "F[" T "]" => DieudonneCovectors.frobenius p k A[T]
local notation "V[" T "]" => DieudonneCovectors.verschiebung p k A[T]
local notation "FV[" T "]" => DieudonneCovectors.frobenius_verschiebung p k A[T]
local notation "VF[" T "]" => DieudonneCovectors.verschiebung_frobenius p k A[T]
local notation "M[" T "]" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "D[" T "]" => (M[T] →ₗ[WittVector p k] EventuallyZero p k k)

variable (h : PrimitiveAffinePointReconstructionStatement p k)
variable [IsAlgClosed k]
local notation "P" => seriesPoints p k h
local notation "B[" T "]" => ComparisonPoints.comparison (seriesPoints p k h) T

private theorem series_bijective (T : PG) : Function.Bijective (B[T]) := by
  have hi : Function.Injective (B[T]) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    exact (P).detect T u (eq_one_of_dualCovector_eq_zero T _ ((P).normalized T u) hu ((P).norms T u))
  obtain ⟨e, _⟩ := WittCovector.perfectFieldCovector p k
  exact ⟨hi, onto (torsionEmbedding (WittVector p k)) e (moduleTorsion p k T)
    (finiteLength_of_finitePTorsion_groupScheme p k T)
    (finiteLength_of_finitePTorsion_groupScheme p k T.dual)
    (dual_length_le p k (P).hasInjectiveComparison T) _ hi⟩

/-- The pairing with values in eventually zero covectors, obtained by inverting
projection of the reconstructed diagonal series points. -/
def seriesPairing (T : PG) : M[T.dual] ≃ₗ[WittVector p k] D[T] :=
  (LinearEquiv.ofBijective (B[T]) (series_bijective p k h T)).symm

local notation "E[" T "]" => seriesPairing p k h T

private theorem cancel (T : PG) (y : M[T.dual]) : B[T] (E[T] y) = y :=
  (E[T]).symm_apply_apply y

theorem seriesPairing_F (T : PG) (y : M[T.dual]) :
    E[T] (F[T.dual] y) = dualF p k V[T] (E[T] y) := by
  apply (series_bijective p k h T).injective
  rw [cancel]
  have he (u : D[T]) : B[T] (dualF p k V[T] u) = F[T.dual] (B[T] u) :=
    dualCovector_frobenius T _ _ ((P).normalized T u) ((P).normalized T _) ((P).dualF T u)
  rw [he, cancel]

theorem seriesPairing_V (T : PG) (y : M[T.dual]) :
    E[T] (V[T.dual] y) = dualV p k F[T] (E[T] y) := by
  apply (series_bijective p k h T).injective
  rw [cancel, seriesComparison_V, cancel]

theorem seriesPairing_natural (T U : PG) (f : T.G ⟶ U.G) (y : M[T.dual]) :
    E[U] (pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) y) =
      (E[T] y).comp (pullbackCovector p k f) := by
  apply (series_bijective p k h U).injective
  rw [cancel]
  have hn (u : D[T]) : B[U] (u.comp (pullbackCovector p k f)) =
      pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) (B[T] u) := by
    have he : ∀ x, CartierSeries.coeff ((toConv (((P).point T u).ofConv.comp
        (pullback f.toMul).hom.toAlgHom)).ofConv x) 0 = Coalgebra.counit (R := k) x := by
      rw [← (P).natural]
      exact (P).normalized U _
    exact (ComparisonPoints.transport U _ _ ((P).normalized U _) he ((P).natural T U f u)).trans
      (dualCovector_comp (T := T) (U := U) f _ ((P).normalized T u) he)
  rw [hn, cancel]

theorem seriesPairing_bidual (T : PG) (y : M[T.dual]) (z : M[T.dual.dual]) {n : ℕ}
    (hy : (V[T.dual])^[n] y = 0) (hz : (V[T.dual.dual])^[n] z = 0) :
    E[T] y (primitiveBidual p k T z) = E[T.dual] z y := by
  have hv (U : PG) (x : M[U.dual]) (hx : (V[U.dual])^[n] x = 0) :
      (dualV p k F[U])^[n] (E[U] x) = 0 := by
    have hs : Function.Semiconj (E[U]) V[U.dual] (dualV p k F[U]) := seriesPairing_V p k h U
    rw [← hs.iterate_right n, hx]
    exact (E[U]).toLinearMap.map_zero
  have he := seriesComparison_bidual p k h T (E[T] y) (E[T.dual] z) (hv T y hy) (hv T.dual z hz)
  rw [cancel, cancel] at he
  exact he

end Langlands.DieudonneCovectors.CartierDual
