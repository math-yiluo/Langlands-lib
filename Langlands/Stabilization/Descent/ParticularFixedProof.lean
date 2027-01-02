import Langlands.Stabilization.Descent.ParticularFixed
import Langlands.Stabilization.TwistedElliptic.PinnedFixedCocharacters
import Langlands.Stabilization.TwistedElliptic.PinnedNormalizerProof
import Langlands.Stabilization.TwistedElliptic.WeylPositive
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.DominantHomFaithfullyFlat
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof

/-! # Fixed points of a pinned automorphism of a complex adjoint group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme TwistedElliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AdjointFixed

variable {k : Type} [Field k]
  {G C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (θ : p.Iso p)
  [Smooth C.X.hom] [IsAffineHom C.X.hom] {i : C ⟶ G}
  (hi : (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i)

include hi in
/-- A fixed cocharacter lifts through the identity component by connectedness of `𝔾ₘ`. -/
private theorem lift (v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hv : v ≫ θ.groupIso.hom = v) :
    ∃ w, w ≫ identityComponentι C ≫ i = v := by
  have hle := (range_le_endomorphismFixedSubgroup_iff _ v).mpr hv
  obtain ⟨w, hw, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C
    isSplitTorus_gm (hi.liftOfLE v hle)
  exact ⟨w, by rw [← Category.assoc, hw, hi.liftOfLE_comp]⟩

variable [IsAlgClosed k]

include hi in
/-- A fixed point of the pinned torus lies in the neutral fixed group. -/
private theorem torus (hZ : Subgroup.center (rationalPoints G) = ⊥)
    (x : rationalPoints G) (hx : x ≫ θ.groupIso.hom.hom.hom = x)
    (ht : x ∈ (SubgroupFunctor.range p.inclusion).carrier (Over.mk (𝟙 _))) :
    x ∈ (SubgroupFunctor.range (identityComponentι C ≫ i)).carrier (Over.mk (𝟙 _)) := by
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp ht
  have hfix : rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t = t := by
    have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
    apply (cancel_mono p.inclusion.hom.hom).mp
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ← θ.square,
      Grp.comp_hom_hom, ← Category.assoc]
    exact hx
  let j := identityComponentι C ≫ i
  let H := ((SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))).comap
    (rationalPoints.map p.inclusion)
  have hH (ν : cocharacterLattice p.torus) (hν : cocharacterLattice.congr θ.torusIso ν = ν)
      (a : kˣ) : p.torusCocharacterPoint ν a ∈ H := by
    have he : (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ θ.groupIso.hom =
        CommGroupScheme.groupHom ν ≫ p.inclusion := by
      rw [Category.assoc, θ.square, ← Category.assoc]
      change CommGroupScheme.groupHom (ν ≫ θ.torusIso.hom) ≫ p.inclusion = _
      rw [cocharacterLattice.congr_apply] at hν
      rw [hν]
    obtain ⟨w, hw⟩ := lift p θ hi _ he
    let u := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm a
    change (u ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ p.inclusion.hom.hom ∈
      (SubgroupFunctor.range (identityComponentι C ≫ i)).carrier _
    refine SubgroupFunctor.mem_range.mpr ⟨u ≫ w.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hw, Grp.comp_hom_hom, Category.assoc]
  obtain ⟨y, hy, hz⟩ := PinnedFixedCocharacters.correct p θ t hfix H hH
  have hz' := center_carrier_le_center G hz
  rw [hZ, Subgroup.mem_bot, map_div, div_eq_one] at hz'
  change rationalPoints.map p.inclusion t ∈ (SubgroupFunctor.range j).carrier _
  rw [hz']
  exact hy

include hi in
/-- Compare a regular fixed cocharacter with its conjugate by a fixed point.
The transporter in the neutral group differs from that point by a fixed torus point. -/
private theorem fixed_mem (hc : IsClosedSubgroup i) (hH : IsConnectedReductive (identityComponent C))
    (hZ : Subgroup.center (rationalPoints G) = ⊥)
    (x : rationalPoints G) (hx : x ≫ θ.groupIso.hom.hom.hom = x) :
    x ∈ (SubgroupFunctor.range (identityComponentι C ≫ i)).carrier (Over.mk (𝟙 _)) := by
  let j := identityComponentι C ≫ i
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hc
  have hX (X : Additive (lieKernel G (CommRingCat.of k)))
      (h : Lie.targetMapLinear θ.groupIso.hom (CommRingCat.of k) X = X) :
      X.toMul.val ∈ (SubgroupFunctor.range j).carrier _ := by
    have hmem : X ∈ (endomorphismFixedSubgroup θ.groupIso.hom).lie k := by
      rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
      exact congrArg (fun Y : Additive (lieKernel G (CommRingCat.of k)) => Y.toMul.val) h
    rw [hi.lie_eq_range_identityComponent k] at hmem
    obtain ⟨Y, rfl⟩ := hmem
    exact SubgroupFunctor.mem_range.mpr ⟨Y.toMul.val, rfl⟩
  obtain ⟨v, hv⟩ := lift p θ hi _ θ.positiveCorootGm_comp
  have hconj : (p.positiveCorootGm ≫ (G.innerIso x).hom) ≫ θ.groupIso.hom =
      p.positiveCorootGm ≫ (G.innerIso x).hom := by
    rw [Category.assoc, GroupScheme.innerIso_hom_comp, hx, ← Category.assoc,
      θ.positiveCorootGm_comp]
  obtain ⟨w, hw⟩ := lift p θ hi _ hconj
  have hT : Dynamic.centralizer (v ≫ j) = SubgroupFunctor.range p.inclusion := by
    rw [show v ≫ j = p.positiveCorootGm from hv]
    exact centralizer_comp_eq_range_of_isRegular p.isConnectedReductive p.isSplitTorus
      p.inclusion p.isMaximalTorus p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum
  obtain ⟨y, hy⟩ := pinnedNormalizer p θ j hH hj hX p.positiveCorootSum
    (WeylRestriction.dominant p) p.isGenericCocharacter_positiveCorootSum v hv
    p.inclusion p.isMaximalTorus v w hT x (by unfold j; rw [hv, hw])
  have hy' : y ≫ j.hom.hom ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) :=
    SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  have hfix : (y ≫ j.hom.hom) ≫ θ.groupIso.hom.hom.hom = y ≫ j.hom.hom := by
    have he : i ≫ θ.groupIso.hom = i := (range_le_endomorphismFixedSubgroup_iff _ i).mp hi.2.le
    rw [Category.assoc, ← Grp.comp_hom_hom, show j ≫ θ.groupIso.hom = j by
      unfold j; rw [Category.assoc, he]]
  have ht := torus p θ hi hZ _ (by rw [MonObj.mul_comp, GrpObj.inv_comp, hfix, hx]) hy
  simpa only [mul_inv_cancel_left] using ((SubgroupFunctor.range j).carrier _).mul_mem hy' ht

end AdjointFixed

/-- The whole equalizer of a finite-order pinned automorphism of an adjoint complex
reductive group is connected, as is every algebraic matrix image of its complex points. -/
theorem adjointFixed : AdjointFixedStatement := by
  intro G _ p θ hZ hθ C i hi hc
  have : IsClosedImmersion i.hom.hom.left := hc
  have : IsAffineHom C.X.hom := by
    have h : IsAffineHom (i.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  obtain ⟨m, hm, he⟩ := hθ.exists_pow_eq_one
  obtain ⟨hC, hH⟩ := finiteOrderFixedReductive ℂ G p.isConnectedReductive (Aut.of θ.groupIso)
    m (Nat.cast_ne_zero.mpr hm.ne') he C i hi hc
  have : Surjective (identityComponentι C).hom.hom.left := by
    apply DominantHom.surjective_of_rational
    intro c
    have hx : c ≫ i.hom.hom ∈ (endomorphismFixedSubgroup θ.groupIso.hom).carrier _ := by
      rw [← hi.2]
      exact SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp (AdjointFixed.fixed_mem p θ hi hc hH hZ _ hx)
    have : Mono i.hom.hom := hi.1
    refine ⟨d, (cancel_mono i.hom.hom).mp ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact hd
  have hconn : ConnectedSpace C.X.left := (identityComponentι C).hom.hom.left.surjective.connectedSpace
    (identityComponentι C).hom.hom.left.continuous
  refine ⟨hconn, fun n R => ?_⟩
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have hmat : (R.restrict i).rationalMatrix = R.rationalMatrix.comp (rationalPoints.map i) := by
    exact MonoidHom.ext (MatrixRepresentation.rationalMatrix_restrict R i)
  rw [← hmat]
  exact Elliptic.DualModelConstruction.isConnected_range_rationalMatrix (R.restrict i)

end Langlands.Stabilization.Descent.ParticularDual
