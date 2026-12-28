import Langlands.Endoscopy.Weighted.CoverPositiveTorus
import Langlands.Endoscopy.Weighted.CoverIntrinsicMass

/-! # The central product at a transporter and the two stabilizer orders -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme CentralProjection CharZeroLocalField SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology

namespace CentralProjection.StabilizerUnits

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {T : Subgroup G} {S : Subgroup H} {a : G} {j : H →* G} (D : StabilizerUnits T S)

/-- Put the lower compact in the coordinates of the covering stabilizer. -/
def transported (a : G) : Subgroup G :=
  (D.U.map T.subtype).map (MulAut.conj a⁻¹).toMonoidHom

theorem mem_transported (g : G) :
    g ∈ D.transported a ↔ a * g * a⁻¹ ∈ D.U.map T.subtype := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change a * (a⁻¹ * x * (a⁻¹)⁻¹) * a⁻¹ ∈ _
    rwa [show a * (a⁻¹ * x * (a⁻¹)⁻¹) * a⁻¹ = x by group]
  · intro h
    refine ⟨_,h,?_⟩
    change a⁻¹ * (a * g * a⁻¹) * (a⁻¹)⁻¹ = g
    group

theorem map_transported {Q : Type*} [Group Q] (q : G →* Q)
    (hc : ∀ g t : G, g * t * g⁻¹ * t⁻¹ ∈ q.ker) (a : G) :
    (D.transported a).map q = (D.U.map T.subtype).map q := by
  unfold transported
  rw [Subgroup.map_map]
  suffices q.comp (MulAut.conj a⁻¹).toMonoidHom = q by rw [this]
  ext x
  have h := hc a⁻¹ x
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem comap_transported (hs : IsStabilizer j T S a) (he : D.U.comap (liftMap hs) = D.V) :
    (D.transported a).comap j = D.V.map S.subtype := by
  ext x
  rw [Subgroup.mem_comap, D.mem_transported, ← he]
  constructor
  · rintro ⟨t,ht,htx⟩
    let y : S := ⟨x,(hs x).mpr (htx ▸ t.property : a * j x * a⁻¹ ∈ T)⟩
    exact ⟨y, show liftMap hs y ∈ D.U from (show t = liftMap hs y from Subtype.ext htx) ▸ ht, rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨liftMap hs y,hy,rfl⟩

variable [IsTopologicalGroup G]

theorem conj_embedding (a : G) : IsEmbedding (MulAut.conj a⁻¹).toMonoidHom :=
  ((Homeomorph.mulLeft a⁻¹).trans (Homeomorph.mulRight (a⁻¹)⁻¹)).isEmbedding

theorem compact_transported (a : G) : IsCompact (D.transported a : Set G) :=
  (D.compact.image (continuous_subtype_val : Continuous (Subtype.val : T → G))).image
    (conj_embedding a).continuous

end CentralProjection.StabilizerUnits

namespace RationalLie.CoverReduction.PowerData

attribute [local instance] actualDescentPointTop descentPointGroup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {A : CoverReduction i M N} (B : A.PowerData)
  {T : Subgroup (rationalPoints G)} {S : Subgroup (rationalPoints H)} {a : rationalPoints G}
  (D : StabilizerUnits T S)
  {X Y : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine X.X.left] [IsAffine Y.X.left]

include B in
/-- Compute the projected compact mass from the actual tori at any transporter. -/
theorem stabilizer_mass (hs : IsStabilizer (rationalPoints.map i) T S a)
    (ht : IsClosed (T : Set (rationalPoints G)))
    (hz : A.O.integralPoints.map (rationalPoints.map A.z) ≤ D.U.map T.subtype)
    (hN : IsReductive N.group)
    (he : N.integralPoints = M.integralPoints.comap (rationalPoints.map i))
    {Q : Type*} [Group Q] (q : rationalPoints G →* Q) (hk : q.ker = (rationalPoints.map i).range)
    (hcomm : ∀ g t : rationalPoints G, g * t * g⁻¹ * t⁻¹ ∈ (rationalPoints.map i).range)
    (hX : IsTorus X.toGrp) (hY : IsTorus Y.toGrp)
    (eX : rationalPoints X.toGrp ≃ₜ* T) (eY : rationalPoints Y.toGrp ≃ₜ* S) :
    projectedMass (M.integralPoints.map q) ((D.U.map T.subtype).map q) =
      (LieSumData.compactOrder A.centerTorus A.torus : ℝ≥0) *
        LieSumData.compactOrder Y hY / LieSumData.compactOrder X hX := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let K : OpenSubgroup (rationalPoints G) :=
    ⟨M.integralPoints, M.isOpen_integralPoints_localField⟩
  let J : OpenSubgroup (rationalPoints H) :=
    ⟨N.integralPoints, N.isOpen_integralPoints_localField⟩
  have hlev (x : rationalPoints H) : x ∈ J ↔ rationalPoints.map i x ∈ K := by
    change x ∈ N.integralPoints ↔ _
    rw [he]
    rfl
  have hv := D.comap_transported hs (D.comap_largest hs ht
    (continuous_rationalPointMap F i.hom.hom) hlev N.isCompact_integralPoints_localField)
  have hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ D.transported a := by
    rintro _ ⟨b,hb,rfl⟩
    have hc : Commute (rationalPoints.map A.z b) a := commute_of_mem_center (A.central _ b) a
    rw [D.mem_transported, ← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    exact hz ⟨b,hb,rfl⟩
  have hd : IsCompact ((D.transported a).comap (rationalPoints.map i) :
      Set (rationalPoints H)) := by
    rw [hv]
    exact D.compact'.image continuous_subtype_val
  obtain ⟨Z₁, hZ₁⟩ := B.center_order
  obtain ⟨G₁, hG₁⟩ := PositiveLevel.stabilizer_order X hX eX D.U D.compact D.largest
  have hh : ∃ P : PositiveLevel (residueChar F) ((D.transported a).comap (rationalPoints.map i)),
      P.order = LieSumData.compactOrder Y hY := by
    rw [hv]
    exact PositiveLevel.stabilizer_order Y hY eY D.V D.compact' D.largest'
  obtain ⟨H₁,hH₁⟩ := hh
  have hc := D.compact_transported a
  rw [← D.map_transported q (by rw [hk]; exact hcomm) a,
    (A.compactProduct_mass hu hN he q hk hc).2.2,
    B.positive_mass hu Z₁ H₁ (G₁.map _ (StabilizerUnits.conj_embedding a)) hc hd,
    PositiveLevel.order_map, hZ₁, hH₁, hG₁]

end RationalLie.CoverReduction.PowerData
end Langlands.Endoscopy.Weighted
