import Langlands.Endoscopy.Weighted.ShiftedRationalLifts
import Langlands.Endoscopy.Weighted.AmbientCharacter

/-! # The two stabilizers of a shifted Lie point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} (B : ShiftedClass p X)

abbrev coverMap : Points K p.group →* Points K B.n.group :=
  p.group.affinePointsTarget B.D.f (CommAlgCat.of F K)

/-- The inverse image of the lower stabilizer is exactly the upper stabilizer. -/
theorem mem_stabilizer_iff (g : Points K p.group) :
    B.coverMap g ∈ isotropy (Points K B.n.group) (extend K B.n.group B.basePoint) ↔
      g ∈ isotropy (Points K p.group) (extend K p.group X) := by
  obtain ⟨_, _, hz⟩ := B.transports
  change adjoint B.n.group K (g ≫ B.D.f.hom.hom)
      (lieKernelMapLinear B.n.group (Algebra.ofId F K) (Lie.targetMapLinear B.D.f F X + B.Z)) =
    lieKernelMapLinear B.n.group (Algebra.ofId F K) (Lie.targetMapLinear B.D.f F X + B.Z) ↔ _
  rw [map_add, lieKernelMapLinear_targetMapLinear, map_add, hz.2,
    DiagramLieCoverClass.adjoint_target, add_left_inj,
    (diagramLeviCover B.D.f B.D.cover).2.1.1.eq_iff]
  rfl

/-- Every element of the lower stabilizer comes from an upper stabilizer
    element times a point of the centre of the lower Levi. -/
theorem stabilizer_split (g : Points K B.n.group)
    (hg : g ∈ isotropy (Points K B.n.group) (extend K B.n.group B.basePoint)) :
    ∃ s : isotropy (Points K p.group) (extend K p.group X),
      ∃ z ∈ Subgroup.center (Points K B.n.group), g = z * B.coverMap s.val := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨G, D, C, d, π, A, a, i, j, h, -, hi, _, hsq, hr⟩ := B.D.cover
  have : Mono i.hom.hom := hi.1
  obtain ⟨s, z, hz, he⟩ := DiagramLeviCoverProof.exists_lift h hi hsq hr g
  have hc : z ∈ Subgroup.center (Points K B.n.group) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp]
    exact (commute_of_mem_center hz (y ≫ i.hom.hom)).symm.eq
  have hZ := center_isotropy B.n.pin.isConnectedReductive (extend K B.n.group B.basePoint) hc
  have hs := (isotropy (Points K B.n.group) (extend K B.n.group B.basePoint)).mul_mem
    ((isotropy _ _).inv_mem hZ) hg
  rw [he, inv_mul_cancel_left] at hs
  exact ⟨⟨s, (B.mem_stabilizer_iff s).mp hs⟩, z, hc, he⟩

variable {A : Type} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
  (d : LieOrbitFactor (Points K p.group) (extend K p.group X) A)

/-- Geometric points of the stabilizer downstairs, with commutativity
    witnessed using the torus coordinates upstairs. -/
def lower (_d : LieOrbitFactor (Points K p.group) (extend K p.group X) A) :
    Subgroup (Points K B.n.group) :=
  isotropy (Points K B.n.group) (extend K B.n.group B.basePoint)

instance lowerAction : MulDistribMulAction (K ≃ₐ[F] K) (B.lower d) :=
  inferInstanceAs (MulDistribMulAction (K ≃ₐ[F] K)
    (isotropy (Points K B.n.group) (extend K B.n.group B.basePoint)))

instance lowerCommGroup : CommGroup (B.lower d) where
  toGroup := inferInstance
  mul_comm x y := by
    obtain ⟨s, z, hz, hx⟩ := B.stabilizer_split x.val x.property
    obtain ⟨t, w, hw, hy⟩ := B.stabilizer_split y.val y.property
    have h : Commute s t := d.e.injective (by rw [map_mul, map_mul, mul_comm])
    have hm : Commute (B.coverMap s.val) (B.coverMap t.val) :=
      (h.map (isotropy _ _).subtype).map B.coverMap
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [hx, hy]
    exact (Commute.mul_left (Subgroup.mem_center_iff.mp hz _).symm
      (Commute.mul_right (Subgroup.mem_center_iff.mp hw _) hm)).eq

/-- On tori the covering homomorphism is read in the given coordinates upstairs. -/
def torusMap : A →* B.lower d :=
  (B.coverMap.comp ((isotropy _ _).subtype.comp d.e.symm.toMonoidHom)).codRestrict
    (B.lower d) (fun a => (B.mem_stabilizer_iff _).mpr (d.e.symm a).property)

theorem torusMap_apply (s : isotropy (Points K p.group) (extend K p.group X)) :
    (B.torusMap d (d.e s)).val = B.coverMap s.val := by
  change B.coverMap (d.e.symm (d.e s)).val = _
  rw [d.e.symm_apply_apply]

/-- The complex of stabilizers with the geometric Galois action. -/
def stabilizerComplex : TorusComplex (K ≃ₐ[F] K) A (B.lower d) where
  act₀ := MulDistribMulAction.toMulAut _ _
  act₁ := MulDistribMulAction.toMulAut _ _
  d := B.torusMap d
  equivariant σ a := by
    obtain ⟨s, rfl⟩ := d.e.surjective a
    apply Subtype.ext
    change (B.torusMap d (σ • d.e s)).val = σ • (B.torusMap d (d.e s)).val
    rw [← d.he, B.torusMap_apply, B.torusMap_apply]
    exact (conjugate_comp B.D.f σ s.val).symm
  regular := IsLocallyConstant

/-- Central components of the geometric decompositions are in the lower torus. -/
def centralComponent (r : rationalPoints B.n.group) : B.lower d :=
  ⟨B.decomposition.z r, Lie.adjoint_eq_self_of_mem_scheme_center _ _
    (B.decomposition.central r) (extend K B.n.group B.basePoint).val⟩

/-- The rational lifts in the two stabilizer tori. -/
def abelianLift : AbelianLift d B.decomposition.lifts (B.stabilizerComplex d)
    (Points K B.n.group) where
  center := by
    have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
    exact center_isotropy p.pin.isConnectedReductive (extend K p.group X)
  action _ _ := rfl
  regular _ hz := hz
  sc := B.coverMap
  equivariant σ g := (conjugate_comp B.D.f σ g).symm
  torus := (B.lower d).subtype
  injective := Subtype.val_injective
  eqv _ _ := rfl
  cover := B.torusMap_apply d
  rat := pointExtend F K B.n.group
  fixed := fun σ r => conjugate_pointExtend B.n.group σ r
  b := B.centralComponent d
  central r := Subgroup.mem_center_iff.mpr fun y =>
    (commute_of_mem_center (B.decomposition.central r) y).symm.eq
  split r := (B.decomposition.split r).trans (commute_of_mem_center (B.decomposition.central r) _).eq

/-- The same complex computes the torus coordinates for abelianization
    of the rational points of the lower Levi. -/
def abelianization : TorusAbelianization (B.stabilizerComplex d) (rationalPoints B.n.group)
    B.coverMap where
  sc := (isotropy _ _).subtype.comp d.e.symm.toMonoidHom
  injective := Subtype.val_injective.comp d.e.symm.injective
  equivariant σ a := by
    obtain ⟨s, rfl⟩ := d.e.surjective a
    change (d.e.symm (σ • d.e s)).val = σ • (d.e.symm (d.e s)).val
    rw [← d.he, d.e.symm_apply_apply, d.e.symm_apply_apply]
    rfl
  torus := (B.lower d).subtype
  faithful := Subtype.val_injective
  cover _ := rfl
  preimage g v hg := by
    have hv : B.coverMap g ∈ B.lower d := hg.symm ▸ v.property
    let s : isotropy (Points K p.group) (extend K p.group X) :=
      ⟨g, (B.mem_stabilizer_iff g).mp hv⟩
    refine ⟨d.e s, ?_⟩
    change (d.e.symm (d.e s)).val = g
    rw [d.e.symm_apply_apply]
  rat := pointExtend F K B.n.group

end Langlands.Endoscopy.Weighted.ShiftedClass
