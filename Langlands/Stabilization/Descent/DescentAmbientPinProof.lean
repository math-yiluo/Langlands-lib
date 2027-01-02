import Langlands.Stabilization.Descent.DescentAmbientPin
import Langlands.Stabilization.TwistedElliptic.MWFrame
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof
import Langlands.GroupScheme.Dynamic.PresentationComparison
import Langlands.GroupScheme.Reductive.RegularCocharacterPinning
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.Lie.DerivedCorootDimensionProof
import Langlands.Endoscopy.Global.DerivedDimensionReductionProof

/-! # The common ambient chamber and the dimension of the derived cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricCoefficients GeometricRoot EndoscopicTorus

namespace DescentGeometry

variable {F : Type} [Field F] {L : QuasiSplitChart F}
  (A : MW.Frame L) (Q : A.T.Geom)

local notation "K" => AlgebraicClosure F

/-- Containment in the Borel of the frame on all test schemes. -/
private theorem torus_le_borel :
    SubgroupFunctor.range A.T.geomT ≤ SubgroupFunctor.range A.P.b := by
  have := A.T.geom_split.smooth
  have : IsReduced (geometric A.T.R.T).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (geometric A.T.R.T).toGrp.X.hom
  apply SubgroupFunctor.range_le_of_algClosed_points A.P.pair.1.isClosedSubgroup
  intro x hx
  have ht : geomEquiv L.group x ∈ A.T.incl.range :=
    (WeylPoints.mem_range_carrier_iff A.T.R.t x).mp hx
  rw [A.torus] at ht
  obtain ⟨y, hy, he⟩ := ht
  have hxy : y = x := (geomEquiv L.group).injective he
  obtain ⟨f, hf⟩ := A.P.pair.2.2
  have hle : SubgroupFunctor.range A.P.t ≤ SubgroupFunctor.range A.P.b := by
    rw [← hf]
    exact range_comp_le f _
  subst y
  exact hle _ hy

/-- Galois stability of the Borel on geometric points implies stability of
its subgroup functor. -/
private theorem borel_invariant (σ : Gal F) :
    SubgroupFunctor.galoisTransport F K L.group σ (SubgroupFunctor.range A.P.b) =
      SubgroupFunctor.range A.P.b := by
  have := A.P.pair.1.smooth
  have : IsReduced A.P.borel.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      A.P.borel.X.hom
  rw [GroupScheme.Descent.GaloisInvariantClosedSubgroup.galoisTransport_range_eq]
  refine GroupScheme.Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points
    A.P.pair.1.isClosedSubgroup (fun τ x hx => ?_) σ
  have he : geomEquiv L.group (GaloisPointComparison.rationalConjugate F K L.group τ x) =
      τ • geomEquiv L.group x :=
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K L.group τ x
  rw [← MW.Splitting.borel_mem, he, A.rational, MW.Splitting.borel_mem]
  exact hx

/-- The action at the unit is the base change of the twist. Applying it
to a dynamic presentation of the Borel leaves the Borel unchanged. -/
private theorem twist_presentation (ν : Adelic.X A.T.R.T)
    (h : SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.T.geomT)) :
    SubgroupFunctor.range A.P.b =
      Dynamic.parabolic (CommGroupScheme.groupHom (A.T.twistX ν) ≫ A.T.geomT) := by
  have ht : (L.actionAt 1).hom = L.twistClosure.hom := by
    change (L.twistClosure ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm 1)).hom = _
    rw [Iso.trans_hom, map_one, innerIso_one_hom, Category.comp_id]
  have h' := (Dynamic.range_eq_parabolic_comp_iso_iff _ _ (L.actionAt 1)).mpr h
  rw [A.P.preservesBorel, Category.assoc, ht, A.T.tbar_twist, ← Category.assoc] at h'
  exact h'

/-- Applying Galois transport to the same dynamic presentation. -/
private theorem galois_presentation (ν : Adelic.X A.T.R.T)
    (h : SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.T.geomT))
    (σ : Gal F) :
    SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom
      (cocharacterLattice.galoisRepresentation F K A.T.R.T σ ν) ≫ A.T.geomT) := by
  rw [cocharacterLattice.galoisRepresentation_apply, cocharacterLattice.groupHom_transport_comp,
    Dynamic.parabolic_transportCocharacter_eq_descentTransport, ← h]
  exact (borel_invariant A σ).symm

variable [NumberField F]

/-- Use the same regular cocharacter for both stability tests. Its
translates need only define the same parabolic. -/
private theorem stable_base : ∃ b : Q.P.Base, StableBase A Q b := by
  let := isAffineHom_group (L := L)
  let := isAffineHom_overClosure (L := L)
  have hb := A.P.pair.1
  have : IsClosedImmersion A.P.b.hom.hom.left := hb.isClosedSubgroup
  have : Mono A.P.b.hom.hom := Over.mono_of_mono_left _
  obtain ⟨f, hf⟩ := exists_lift_of_range_le A.P.b A.T.geomT (torus_le_borel A)
  have hB := regularCocharacterBorel K _ L.reductiveClosure (geometric A.T.R.T)
    A.T.geomT A.T.geom_split A.T.geom_maximal
  obtain ⟨ν, hreg, hrep⟩ := hB.2.2 _ _ f hb hf
  have hν : ∀ j, Q.P.root' j ν ≠ 0 := by
    intro j
    change Q.P.toLinearMap (Q.P.root j) ν ≠ 0
    rw [Q.toLinearMap_eq]
    exact hreg _ (Q.root_mem j)
  let := Q.reduced
  let b := IsRootDatumOf.regularCocharacterBase F K (P := Q.P) ν hν
  have hpos (j : Q.J) : b.IsPos j ↔ 0 < latticePairing (geometric A.T.R.T) (Q.P.root j) ν :=
    IsRootDatumOf.regularCocharacterBase_isPos F K A.T.R.t Q.isRootDatum ν hν j
  have hsupp (s : Equiv.Perm Q.J) (e : Ch A.T.R.T ≃ₗ[ℤ] Ch A.T.R.T)
      (ξ : Adelic.X A.T.R.T) (he : ∀ j, Q.P.root (s j) = e (Q.P.root j))
      (hp : ∀ χ, latticePairing (geometric A.T.R.T) (e χ) ξ =
        latticePairing (geometric A.T.R.T) χ ν)
      (hm : SubgroupFunctor.range A.P.b =
        Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ A.T.geomT))
      (j : Q.J) : s j ∈ b.support ↔ j ∈ b.support := by
    have hr : IsRegularCocharacter A.T.geomT ξ := by
      intro α hα
      rw [← Q.isRootDatum.2.1] at hα
      obtain ⟨i, rfl⟩ := hα
      obtain ⟨i, rfl⟩ := s.surjective i
      rw [he, hp]
      exact hreg _ (Q.root_mem i)
    have hs := (hB.2.1 ν ξ hreg hr).mp (hrep.2.symm.trans hm)
    refine b.mem_support_equiv_iff_of_isPos Q.P s e he (fun i => ?_) j
    rw [hpos, hpos, hs _ (Q.root_mem (s i)), he, hp]
  refine ⟨b, ?_, ?_⟩
  · exact hsupp Q.σ A.T.twistCh (A.T.twistX ν) Q.root_σ
      (fun χ => latticePairing_congr A.T.twistGeom χ ν) (twist_presentation A ν hrep.2)
  · intro σ a
    let s := IsRootDatumOf.galoisRootIndexEquiv F K A.T.R.t Q.isRootDatum σ
    have he := IsRootDatumOf.galoisRootIndexEquiv_root F K A.T.R.t Q.isRootDatum σ
    have hs := hsupp s (characterLattice.galoisEquiv F K A.T.R.T σ)
      (cocharacterLattice.galoisRepresentation F K A.T.R.T σ ν) he
      (fun χ => latticePairing_galoisRepresentation F K A.T.R.T σ χ ν)
      (galois_presentation A ν hrep.2 σ)
    have hmem (o : A.T.OrbitRoot) : o ∈ Q.orbitOf '' b.support ↔ Q.idx o.toRoot ∈ b.support := by
      constructor
      · rintro ⟨j, hj, rfl⟩
        rwa [Q.idx_orbitOf]
      · exact fun hj => ⟨_, hj, Q.orbitOf_idx o⟩
    have hi : Q.idx (Q.galOrbit σ a).toRoot = s (Q.idx a.toRoot) := by
      apply Q.idx_eq_iff.mpr
      rw [show Q.P.root (s (Q.idx a.toRoot)) = _ from he _, Q.root_idx]
      rfl
    rw [hmem, hmem, hi]
    exact hs _

/-- The isogeny of the triplet, followed by the geometric comparison of
its derived subgroup with the derived subgroup in the frame. -/
private theorem dimension (X : Triplet F) (D : TwistedInnerForm X.twist L) (b : Q.P.Base) :
    X.dimSC = Nat.card A.T.OrbitRoot + Nat.card (Q.orbitOf '' b.support) := by
  let C : Geometric.Component F :=
    ⟨L.group, L.quasiSplit.isConnectedReductive, A.T.R.DG, A.T.R.dG,
      A.T.R.coverG.isDerivedSubgroup, A.T.R.CG, A.T.R.πG, A.T.R.coverG.isSimplyConnectedCover⟩
  have hsc : X.dimSC = X.group.derivedDimension := by
    have := X.group.cover.isSemisimple.isConnectedReductive.smooth
    have := X.group.cover.isSemisimple.isConnectedReductive.isAffineHom
    have := X.group.cover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
    have := X.group.cover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
    exact GroupScheme.Lie.finrank_kernel_eq_of_isogeny X.group.π
      X.group.cover.isCentralIsogeny.isIsogeny
  have hi : C.derivedDimension = X.group.derivedDimension :=
    Geometric.Component.derivedDimension_eq_of_localGroupIso
      (LocalGroupIso.baseChangeIsoEquiv (G := X.group.G) (H := C.G)
        (U := Geometric.barSpec F) D.groupIso)
  have hc : C.derivedDimension = Nat.card Q.J +
      Module.finrank ℤ (Submodule.span ℤ (Set.range Q.P.coroot)) :=
    derivedLieDimensionCoroot F L.group L.quasiSplit.isConnectedReductive A.T.R.DG
      A.T.R.dG A.T.R.coverG.isDerivedSubgroup A.T.R.T A.T.R.t A.T.R.maxT
      L.reductiveClosure Q.J Q.P Q.isRootDatum Q.reduced
  let e : Q.J ≃ A.T.OrbitRoot :=
    ⟨Q.orbitOf, fun a => Q.idx a.toRoot, Q.idx_orbitOf, Q.orbitOf_idx⟩
  rw [hsc, ← hi, hc, Nat.card_congr e, Nat.card_image_of_injective (f := Q.orbitOf) e.injective]
  exact congrArg (_ + ·) (Module.finrank_eq_nat_card_basis b.flip.toWeightBasisInt)

end DescentGeometry

/-- The ambient base can be chosen stable under the two original actions.
The count of roots and simple roots gives the cover dimension for every base. -/
theorem descentAmbientPin : DescentAmbientPinStatement := by
  intro F _ _ L A Q
  exact ⟨DescentGeometry.stable_base A Q, DescentGeometry.dimension A Q⟩

end Langlands.Stabilization.Descent
