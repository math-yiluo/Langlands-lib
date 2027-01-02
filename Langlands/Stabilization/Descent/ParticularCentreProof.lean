import Langlands.Stabilization.Descent.ParticularCentre
import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.Reductive.SemisimpleFiniteProduct
import Langlands.GroupScheme.SimplyConnected.SemisimpleFieldExtensionProof
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness
import Langlands.Stabilization.TwistedElliptic.FixedWeylProof
import Langlands.Stabilization.TwistedElliptic.MWNeutral

/-! # Weyl symmetry at all geometric origins of a particular triplet -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme GeometricCoefficients StableParameters TwistedElliptic
open Endoscopy.SimultaneousTransfer GaloisH1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

/-- A connected reductive subgroup fixed by the twist maps into the neutral
centralizer at the pinned origin. -/
private theorem mem_connected_one (j : G ⟶ L.group) (hG : IsConnectedReductive G)
    (hj : j ≫ L.twist.hom = j) (x : Geom G) : onPoints j x ∈ L.connectedPoints 1 := by
  let bc := GroupScheme.baseChange (toAlgebraicClosure F)
  let C := MW.Neutral.C L 1
  have hr : (endomorphismFixedSubgroup L.twistClosure.hom).IsRepresentedBy C.hom := by
    have ha : (L.actionAt 1).hom = L.twistClosure.hom := by
      rw [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
        Category.comp_id]
    rw [← ha]
    exact C.represents
  have he : bc.map j ≫ L.twistClosure.hom = bc.map j := by
    change bc.map j ≫ bc.map L.twist.hom = _
    rw [← bc.map_comp, hj]
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr he
  have hK := hG.baseChange_fieldPoint (toAlgebraicClosure F)
  have := hK.connectedSpace
  have hsub : SubgroupFunctor.range (bc.map j) ≤
      SubgroupFunctor.range (identityComponentι C.group ≫ C.hom) := by
    apply SubgroupFunctor.range_le_of_factor (IdentityComponent.factor C.group (hr.liftOfLE _ hle))
    rw [IdentityComponent.factor_identityComponentι_assoc, hr.liftOfLE_comp]
  obtain ⟨y, rfl⟩ := (geomEquiv G).surjective x
  refine ⟨_, hsub _ (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩), WeylRestriction.point j y⟩

private theorem local_one (A : MW.Frame L) : A.T.weyl ≤ A.localWeyl 1 := by
  obtain ⟨H, j, hH, _, hj, _, _, _, _, hw⟩ := fixedWeyl A.T A.geometric
  intro w h
  obtain ⟨x, hx⟩ := hw w h
  exact ⟨_, mem_connected_one j hH.isConnectedReductive hj x, hx⟩

private theorem central_origin (M : Model A D) (e : Origin A) :
    M.central (M.present 1 e) = ⊤ := by
  let e₀ : Origin A := QuotientGroup.mk (1 : centre A)
  have h : A.T.Represents 1 (M.present 1 e₀) := by
    refine ⟨1, map_one _, ?_⟩
    rw [show e₀ = QuotientGroup.mk (1 : centre A) from rfl, M.present_mk, Subgroup.coe_one, one_mul]
  rw [M.generated 1 e, ← M.generated 1 e₀]
  exact top_unique fun w _ => (M.central_iff _ _ h w).mpr (local_one A w.property)

private theorem fixes_origin (M : Model A D) (e : Origin A) (w : A.T.weyl) :
    w.val (M.present 1 e) = M.present 1 e := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  rw [M.present_mk, one_mul]
  obtain ⟨n, hn⟩ := w.property
  obtain ⟨u, hu, _, hw⟩ := hn.1 z.val
  have hz : A.T.incl z.val ∈ Subgroup.center (Geom L.group) := z.property
  rw [Subgroup.mem_center_iff.mp hz n, mul_inv_cancel_right] at hu
  rw [hw, A.geometric.1 hu.symm]

/-- The geometric group of the chart is semisimple by the product
presentation of the given restriction of scalars. -/
private theorem chart_semisimple {X : Triplet F} (D : TwistedInnerForm X.twist L)
    (hX : X.Particular) : IsSemisimple (overClosure L.group) := by
  obtain ⟨_, E, hE, aE, fE, H, hH, aH, fH, sc, _, _, i, _⟩ := hX
  let K := AlgebraicClosure F
  let B := fun τ : E →ₐ[F] K =>
    (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj H
  have hB (τ : E →ₐ[F] K) : IsSemisimple (B τ) := by
    let : Algebra E K := τ.toRingHom.toAlgebra
    exact isSemisimpleFieldExtension E K H sc.isSemisimple
  let iso := D.groupIso.symm ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso i ≪≫
    AffineWeil.embeddingProductIso F E K (fun _ => IsAlgClosed.splits _) H
  exact (IsSemisimple.pi B hB).of_iso iso

omit [NumberField F] in
private theorem finite_geometric_centre (hs : IsSemisimple (overClosure L.group)) :
    Finite (Subgroup.center (Geom L.group)) := by
  obtain ⟨Z, z, hz, hfin⟩ := hs.hasFiniteCenter
  have : Finite (rationalPoints Z) :=
    Langlands.AlgebraicGeometry.PointTopology.finite_rationalPoint_of_isFinite _ Z.X
  have hc : (rationalPoints.map z).range =
      Subgroup.center (rationalPoints (overClosure L.group)) := by
    have h := infiniteFieldCenterComparison _ _ hs.isConnectedReductive
    unfold RationalCenterComparison schemeCenterPoints at h
    rw [← hz.2] at h
    exact h
  have : Finite (Subgroup.center (rationalPoints (overClosure L.group))) := by
    rw [← hc]
    exact Finite.of_surjective (rationalPoints.map z).rangeRestrict
      (rationalPoints.map z).rangeRestrict_surjective
  exact Finite.of_equiv _ (Subgroup.centerCongr (geomEquiv L.group)).toEquiv

omit [NumberField F] in
private theorem finite_origins (A : MW.Frame L) (hs : IsSemisimple (overClosure L.group)) :
    Finite (Origin A) := by
  have := finite_geometric_centre hs
  let f : centre A → Subgroup.center (Geom L.group) := fun z => ⟨A.T.incl z.val, z.property⟩
  have : Finite (centre A) := Finite.of_injective f fun _ _ h =>
    Subtype.ext (A.geometric.1 (congrArg Subtype.val h))
  infer_instance

theorem particularCentre : ParticularCentreStatement := by
  intro F _ _ X L A D M hX
  exact ⟨finite_origins A (chart_semisimple D hX), fixes_origin M, central_origin M⟩

end Langlands.Stabilization.Descent.PrenormParameters
