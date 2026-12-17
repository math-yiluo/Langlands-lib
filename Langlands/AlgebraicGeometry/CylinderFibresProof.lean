import Langlands.AlgebraicGeometry.ArcImage
import Langlands.Algebra.AffineJet.Truncation
import Langlands.Algebra.AffineJet.JetFibreProof

/-! # Rational fibres of a cylinder on affine jet space -/

set_option autoImplicit false

namespace Langlands.AffineJet

/-- The rational jets of a realization are precisely the truncations of its arcs. -/
theorem Realizes.point_mem_iff_mem_image {k J : Type*} [Field k] {N : ℕ}
    {S : Set (J → PowerSeries k)} {Z : Set (space k J N)} (hZ : Realizes S Z)
    (z : J × Fin N → k) : point (RingHom.id k) z ∈ Z ↔ z ∈ truncate N '' S := by
  constructor
  · intro hz
    refine ⟨lift z, (hZ.2.2 _).mpr ?_, truncate_lift z⟩
    rwa [truncate_lift]
  · rintro ⟨x, hx, rfl⟩
    exact (hZ.2.2 x).mp hx

/-- Every rational fibre on the jet locus is a finite union of affine planes of
dimension equal to the common Jacobian order on the cylinder. -/
theorem cylinderFibres : CylinderFibresStatement := by
  intro k J _ _ _ f S N e Z hN hS hZ hord hfin y
  obtain ⟨hfibre, hdim, _⟩ := jetFibre k J f S e N (lift y) hN hS hord
  rw [truncate_lift] at hfibre
  let plane := fun x : J → PowerSeries k =>
    (truncate N x, LinearMap.ker (jetLinearMap N (jacobianAt f x)))
  refine ⟨_, (hfin (lift y)).image plane, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hd := hdim x hx.1
    rw [fibreComponent, AffineSubspace.direction_mk'] at hd
    exact hd
  · intro z
    simp_rw [hZ.point_mem_iff_mem_image]
    rw [hfibre, Set.mem_iUnion₂, Set.exists_mem_image]
    simp only [exists_prop, SetLike.mem_coe, fibreComponent, AffineSubspace.mem_mk',
      vsub_eq_sub, plane]

end Langlands.AffineJet
