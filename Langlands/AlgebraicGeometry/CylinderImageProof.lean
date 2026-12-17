import Langlands.AlgebraicGeometry.ArcImage
import Langlands.AlgebraicGeometry.CylinderFibresProof
import Langlands.AlgebraicGeometry.JetImagePointsProof
import Langlands.AlgebraicGeometry.JetImageCodimensionProof
import Langlands.Algebra.AffineJet.ImageAdmissibleProof
import Langlands.Algebra.AffineJet.PolynomialTruncationProof
import Langlands.Algebra.AffineJet.Truncation

/-! # Detecting a cylinder image by its rational jets -/

set_option autoImplicit false

namespace Langlands.AffineJet

universe u v

/-- The image of a cylinder of constant Jacobian order `e` with finite fibres is
admissible at level `N`, and its jet locus has codimension increased by `e`. -/
theorem cylinderImage : CylinderImageStatement.{u,v} := by
  intro k J _ _ _ _ f S N e Z hN hS hZ hirr hord hfin
  have hT := imageAdmissible k J f S (N - e) e N hS (fun x hx => (hord x hx).le) hN
    (by omega)
  have hfib := cylinderFibres k J f S N e Z hN hS hZ hord hfin
  obtain ⟨hcon, him, hcod⟩ := jetImageCodimension k J N e f Z hZ.2.1 hirr hfib
  refine ⟨hT, hcon, him, ?_, hcod⟩
  intro y
  have hjet : point (RingHom.id k) (truncate N y) ∈ jetMorphism N f '' Z ↔
      ∃ z, point (RingHom.id k) z ∈ Z ∧ evalJet N f z = truncate N y := by
    have hid : PowerSeries.map (RingHom.id k) = RingHom.id (PowerSeries k) := rfl
    simpa only [hid, MvPolynomial.map_id] using
      (jetImagePoints k J N f k (RingHom.id k)).2 Z hZ.2.1 (truncate N y)
  rw [hjet]
  have heval := (polynomialTruncation.{u,v,v,u} k J J N f).1
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨truncate N x, (hZ.2.2 x).mp hx, heval x⟩
  · rintro ⟨z, hz, hy⟩
    have hx : lift z ∈ S := (hZ.2.2 _).mpr (by rwa [truncate_lift])
    unfold Admissible at hT
    rw [hT]
    exact ⟨evalArc f (lift z), ⟨lift z, hx, rfl⟩, by rw [← heval, truncate_lift, hy]⟩

end Langlands.AffineJet
