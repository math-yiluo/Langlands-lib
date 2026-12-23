import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Geometry.Building.ReductiveModelTorusProof
import Langlands.GroupScheme.Rational.QuasiSplitAdaptedSplitTorus
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.SimplyConnected.DescendedComponentPinning

/-! # Conjugating a maximally split maximal torus into a rational pinning chamber -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Langlands.Geometry.Building DiagramForwardEllipticLeviProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace DiagramPinned
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
  (r : DiagramPinned F K)

/-- A rational conjugation placing the given torus inside the torus
of the pinning, with the map of group schemes retained. -/
structure Placement {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ r.group) where
  x : rationalPoints r.group
  f : T.toGrp ⟶ r.pin.torus.toGrp
  factor : t ≫ (r.group.innerIso x).hom = f ≫ r.pin.inclusion

omit [CharZero F] [IsAlgClosure F K] in
private theorem maximal : IsMaximalTorus r.pin.inclusion := by
  have hT : IsTorus r.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, r.pin.isSplitTorus⟩
  have : IsAffine r.pin.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : IsAffine r.group.X.left := isAffine_of_isAffineHom r.group.X.hom
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hi := IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) r.pin.isMaximalTorus.2.1
  exact IsMaximalTorus.of_baseChange hi r.pin.isMaximalTorus

/-- A maximal split torus whose entire centralizer factors through the
pinned torus. The rational direction is the sum of the positive coroots. -/
theorem exists_axis (hr : r.RationalChamber) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ r.group),
      IsMaximalSplitTorus a ∧ torusCentralizer a ≤ SubgroupFunctor.range r.pin.inclusion := by
  obtain ⟨s, ⟨face⟩⟩ := diagramStandardLevi r (positiveCorootSum r) hr
    (positiveCorootSum_dominant r)
    (fun σ => coweight_positiveCorootSum r _ (pinningStar r.pin σ).property)
  have hempty : IsEmpty s.pin.rootIndex := by
    refine ⟨fun j => ?_⟩
    have hj : face.index j ∈ {i | r.datum.datum.root' i (positiveCorootSum r) = 0} :=
      face.image ▸ ⟨j, rfl⟩
    rw [Set.mem_ofPred_eq, root'_positiveCorootSum] at hj
    exact r.datum.base.height_ne_zero (face.index j) (by omega)
  have hiso := IsConnectedReductive.isIso_of_roots_eq_empty s.pin.isConnectedReductive
    s.pin.isSplitTorus s.pin.isMaximalTorus
    ((s.pin.isRootDatum.2.1).symm.trans (Set.range_eq_empty _))
  have hZ : IsTorus s.group :=
    ⟨K, inferInstance, inferInstance, IsSplitTorus.of_iso
      (@asIso _ _ _ _ _ hiso).symm s.pin.isSplitTorus⟩
  obtain ⟨A, a, ha, _, _, hle⟩ := exists_maximalSplitTorus_through_cocharacter
    (CommGroupScheme.groupHom face.cochar ≫ r.pin.inclusion)
  refine ⟨A, a, ha, hle.trans ?_⟩
  have hG := IsConnectedReductive.of_fieldExtension (K := K) r.pin.isConnectedReductive
  have : Smooth r.group.X.hom := hG.smooth
  obtain ⟨_, b, hb, hrep⟩ := face.split
  have hclosed := hb.1.isClosedSubgroup_torusCentralizer b hrep
  have hpin := range_le_centralizer_groupHom_comp r.pin.inclusion face.cochar
  let k := face.centralizer.factorHom _ hpin
  have hk : k ≫ face.incl = r.pin.inclusion := face.centralizer.factorHom_comp _ _
  have : IsIso k := r.maximal.2.2 { s.group with comm := hZ.isCommMonObj }
    face.incl k hZ hclosed hk
  rw [← face.centralizer.2]
  conv_rhs => rw [← hk]
  exact (SubgroupFunctor.range_iso_comp (asIso k) face.incl).symm.le

/-- Rationally place a maximally split maximal torus in the pinned torus. -/
theorem exists_placement (hr : r.RationalChamber)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ r.group)
    (ht : IsMaximallySplitMaximalTorus t) : Nonempty (r.Placement t) := by
  have hG : IsConnectedReductive r.group :=
    IsConnectedReductive.of_fieldExtension (K := K) r.pin.isConnectedReductive
  have : Smooth r.group.X.hom := hG.smooth
  have : ConnectedSpace r.group.X.left := hG.connectedSpace
  obtain ⟨A, a, ha, hle⟩ := r.exists_axis hr
  obtain ⟨B, b, f, hb, hf⟩ := ht.2
  obtain ⟨x, e, he⟩ := smoothMaximalSplitTorusConjugacy F r.group B A b a hb ha
  let u := t ≫ (r.group.innerIso x).hom
  have hu : (e.inv ≫ f) ≫ u = a := by
    dsimp only [u]
    rw [Category.assoc, ← Category.assoc f, hf, he, Iso.inv_hom_id_assoc]
  have hsub := (range_le_torusCentralizer u).trans
    ((torusCentralizer_le_of_factor u a _ hu).trans hle)
  have : IsClosedImmersion r.pin.inclusion.hom.hom.left := r.maximal.2.1
  have hrep : (SubgroupFunctor.range r.pin.inclusion).IsRepresentedBy r.pin.inclusion :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  exact ⟨x, hrep.factorHom u hsub, (hrep.factorHom_comp u hsub).symm⟩

end DiagramPinned
end Langlands.Endoscopy.Weighted
