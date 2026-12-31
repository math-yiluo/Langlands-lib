import Langlands.Stabilization.Local.WeightedPadic.EllipticKernel
import Langlands.Stabilization.Local.WeightedPadic.EllipticSlice
import Langlands.Endoscopy.SimultaneousTransfer.SliceStabilizer
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular
import Langlands.Endoscopy.SimultaneousTransfer.EllipticTransition
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Openness of the strongly regular elliptic locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open StableRepresentatives
open private RegularModel.geometric_power from Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus

namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G}
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "up" => rationalExtend F (AlgebraicClosure F) G
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

private theorem translate_semisimple [CharZero F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) {z : rationalPoints G} (hz : z ∈ (rationalTwist α).centralizer p) :
    TwistedSemisimple α (z * p) := by
  have : IsAffineHom (GK).X.hom := hG.baseChange_toAlgebraicClosure.isAffineHom
  obtain ⟨B, T, i, j, hp, e, d, hb, ht⟩ := m.semisimple
  obtain ⟨k, hk, s, hs⟩ := RegularModel.geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht hk hs
  have hr : (endomorphismFixedSubgroup ((BC).mapIso (adjointAt α p)).hom).IsRepresentedBy
      ((BC).map m.i) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  have : IsCommMonObj m.Z.X := m.commutative
  have : IsCommMonObj ((BC).obj m.Z).X :=
    Functor.isCommMonObj_obj (F := Over.pullback (baseMap F K)) (M := m.Z.X)
  have hfix : up z ∈ (endomorphismFixedSubgroup ((BC).mapIso (adjointAt α p)).hom).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    rw [mem_endomorphismFixedSubgroup]
    apply (conj_eq_self_iff α p _).mp
    rw [← conj_ext, show (rationalTwist α).conj z p = p from hz]
  obtain ⟨t, htz⟩ := SubgroupFunctor.mem_range.mp (D.fixed_le_torus hr _ hfix)
  obtain ⟨r, hr⟩ := hp.2.2
  have heq : ((BC).mapIso (adjointAt α (z * p))).hom =
      ((BC).mapIso (adjointAt α p)).hom ≫ (GroupScheme.innerIso (GK) (up z)).hom := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, adjointAt, adjointAt, Iso.trans_hom,
      Iso.trans_hom, innerIso_mul_hom, ← Category.assoc, Functor.map_comp,
      baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint]
  refine ⟨B, T, i, j, hp, e ≪≫ B.innerIso (t ≫ r.hom.hom), d ≪≫ GroupScheme.innerIso T.toGrp t, ?_, ?_⟩
  · rw [heq, ← Category.assoc, hb, Iso.trans_hom, Category.assoc, Category.assoc,
      GroupScheme.innerIso_hom_comp, Category.assoc, ← Grp.comp_hom_hom, hr, htz]
  · rw [heq, ← Category.assoc, ht, Iso.trans_hom, Category.assoc, Category.assoc,
      GroupScheme.innerIso_hom_comp, htz]

private theorem fixed_eq_of_geometric [CharZero F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (h : geometricStabilizer α p = geometricStabilizer α q) :
    endomorphismFixedSubgroup (adjointAt α p).hom =
      endomorphismFixedSubgroup (adjointAt α q).hom := by
  obtain ⟨P, i, hi, hic⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α p).hom
  obtain ⟨Q, j, hj, hjc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α q).hom
  obtain ⟨_, _, _⟩ := fieldExtension_fpqc F K
  apply SubgroupFunctor.eq_of_isRepresentedBy_baseChange_eq (baseMap F K) hi hj
  have : Smooth P.X.hom := affineCartierSmooth F P hic.isAffineHom hic.locallyOfFiniteType
  have : Smooth Q.X.hom := affineCartierSmooth F Q hjc.isAffineHom hjc.locallyOfFiniteType
  apply ((hi.baseChange _).eq_iff_algClosed_points_of_smooth (hj.baseChange _)
    (hic.baseChange _) (hjc.baseChange _)).mpr
  rw [← FiniteOrderFixed.endomorphismFixedSubgroup_baseChange,
    ← FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
  ext x
  rw [mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup]
  exact (conj_eq_self_iff α p x).symm.trans
    ((show x ∈ geometricStabilizer α p ↔ x ∈ geometricStabilizer α q by rw [h]).trans
      (conj_eq_self_iff α q x))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [CharZero F]

private theorem elliptic_slice (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) (he : EllipticAt α p) :
    ∀ᶠ q in 𝓝 p, q * p⁻¹ ∈ (rationalTwist α).centralizer p →
      Nonempty (RegularModel α q) ∧ EllipticAt α q := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hnear := geometricStabilizer_near hG hα m
  have ht : Tendsto (fun q => q * p⁻¹) (𝓝 p) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun q : rationalPoints G => q * p⁻¹) from
        continuous_id.mul continuous_const).tendsto p
  filter_upwards [ht.eventually hnear] with q hq
  intro hz
  have hs := translate_semisimple hG hα m hz
  have hfix := fixed_eq_of_geometric (hq hz)
  rw [inv_mul_cancel_right] at hs hfix
  refine ⟨⟨{ semisimple := hs, Z := m.Z, i := m.i, represents := by rw [hfix]; exact m.represents
             commutative := m.commutative, torus := m.torus }⟩, ?_⟩
  intro ψ hψ
  apply he ψ
  rw [← range_le_endomorphismFixedSubgroup_iff, ← hfix, range_le_endomorphismFixedSubgroup_iff]
  exact hψ

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- On a small slice the same full fixed group works, and conjugation transports it. -/
theorem openElliptic : OpenElliptic := by
  intro F _ _ _ _ _ M
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨⟨m⟩, he⟩ := hp
  have h := RegularSlice.elliptic_slice M.D.reductive M.D.finiteOrder m he
  filter_upwards [RegularSlice.near_with_conjugator M.D.reductive M.D.finiteOrder
    ⟨p, ⟨m⟩⟩ h (V := Set.univ) univ_mem] with y hy
  obtain ⟨q, hq, hz, g, _, rfl⟩ := hy
  obtain ⟨⟨n⟩, e⟩ := hq hz
  exact ⟨⟨n.transport (M.G.innerIso g) (adjointAt_conj _ _ _)⟩,
    e.of_iso (M.G.innerIso g) (adjointAt_conj _ _ _)⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
