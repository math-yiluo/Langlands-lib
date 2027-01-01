import Langlands.Endoscopy.Classification.OrderedRealization
import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.Endoscopy.Classification.LocalPrincipalStrictProof
import Langlands.Endoscopy.Classification.OrderedAubertProof
import Langlands.Endoscopy.Classification.OrderedConnectedProof
import Langlands.Endoscopy.Classification.OrderedCosetsProof
import Langlands.Endoscopy.Classification.OrderedDeepProof
import Langlands.Endoscopy.Classification.OrderedDescentProof
import Langlands.Endoscopy.Classification.OrderedImageProof
import Langlands.Endoscopy.Classification.OrderedLiftingProof
import Langlands.Endoscopy.Classification.OrderedMatchingProof
import Langlands.Endoscopy.Classification.OrderedOrbitalProof
import Langlands.Endoscopy.Classification.OrderedOrthogonalProof
import Langlands.Endoscopy.Classification.OrderedPacketSignsProof
import Langlands.Endoscopy.Classification.OrderedPartitionProof
import Langlands.Endoscopy.Classification.OrderedRegularProof
import Langlands.Endoscopy.Classification.OrderedRestrictionProof
import Langlands.Endoscopy.Classification.OrderedStrictProof
import Langlands.Endoscopy.Classification.OrderedSupportProof
import Langlands.Endoscopy.Classification.OrderedWeightsProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof
import Langlands.Endoscopy.Transfer.MatchingProof
import Langlands.Representation.Jacquet.DeepCosetsProof
import Langlands.Representation.Jacquet.DeepTranslateProof

/-! # Ordered transfer for both normalizations of the matching tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable SimultaneousTransfer HarmonicAnalysis
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a l z j k m

open private PacketTable.scaleEquiv PacketTable.corr_ne PacketTable.tensor_scale
  from Langlands.Endoscopy.Classification.LocalIndexProof

namespace PacketTable
section Scaling
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

private lemma cast_scale {H J : B.C.G} (e : H = J) (z : ℂ) (t : B.S.ConnectedTest H) :
    (e ▸ B.scale H z t : B.S.ConnectedTest J) = B.scale J z (e ▸ t) := by
  cases e
  rfl

private lemma Side.atKey_scale {x : Key K} {N : Multiset B.C.Block} (d : B.Side x N)
    (z : ℂ) (t : B.S.ConnectedTest d.factor.param.group) :
    d.atKey rfl (B.scale _ z t) = B.scale _ z (d.atKey rfl t) := by
  unfold atKey
  exact cast_scale _ z t

private lemma realize_scale (H : B.C.G) (z : ℂ) (t : B.S.ConnectedTest H)
    (v : B.S.Irr H →₀ ℂ) :
    B.S.realize H v (B.scale H z t).val = B.S.realize H (z • v) t.val := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hv hw => rw [map_add, Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
  | single π c =>
    have e : B.S.theta H π (B.scale H z t).val = z * B.S.theta H π t.val :=
      map_smul ((B.Y.group H).theta π) z (t.val : SchwartzBruhat (B.Y.group H).X)
    rw [ECR.Spectrum.realize_single, ECR.Spectrum.realize_single, e, mul_left_comm]

private lemma duality_scale (M : B.Models) (P : ECR.Parameter.{u,v,w,i} B.C)
    (z : ℂ) (t : B.S.ConnectedTest P.group) (v : B.S.Irr P.group →₀ ℂ) :
    (B.duality M).realize P 0 v (B.scale P.group z t).val =
      (B.duality M).realize P 0 (z • v) t.val := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hv hw => rw [map_add, Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
  | single π c =>
    rw [Duality.realize_single, Duality.realize_single]
    have e : (B.duality M).virtual P 0 π (B.scale P.group z t).val =
        z * (B.duality M).virtual P 0 π t.val := by
      change (if B.C.kind P.group = .evenO ∧ 0 ∉ P.family.plus then
        (M P.group).outer π _ else (M P.group).inner π _) =
        z * (if B.C.kind P.group = .evenO ∧ 0 ∉ P.family.plus then
          (M P.group).outer π _ else (M P.group).inner π _)
      split
      · exact map_smul ((M P.group).outer π) z (t.val : SchwartzBruhat (B.Y.group P.group).X)
      · exact map_smul ((M P.group).inner π) z (t.val : SchwartzBruhat (B.Y.group P.group).X)
    rw [e, mul_left_comm]

private lemma Side.realize_atKey_scale {x : Key K} {N : Multiset B.C.Block} (d : B.Side x N)
    (z : ℂ) (t : B.S.ConnectedTest d.factor.param.group)
    (v : B.S.Irr (B.P d.key).group →₀ ℂ) :
    B.S.realize _ v (d.atKey rfl (B.scale _ z t)).val =
      B.S.realize _ (z • v) (d.atKey rfl t).val := by
  rw [Side.atKey_scale, realize_scale]

private lemma Side.duality_atKey_scale {x : Key K} {N : Multiset B.C.Block} (d : B.Side x N)
    (M : B.Models) (z : ℂ) (t : B.S.ConnectedTest d.factor.param.group)
    (v : B.S.Irr (B.P d.key).group →₀ ℂ) :
    (B.duality M).realize (B.P d.key) 0 v (d.atKey rfl (B.scale _ z t)).val =
      (B.duality M).realize (B.P d.key) 0 (z • v) (d.atKey rfl t).val := by
  rw [Side.atKey_scale, duality_scale]

/-- Absorb the tensor ratio into the first virtual character and then
recover every original pair of tests by invertibility of that ratio. -/
theorem Transfers.endoscopicAubert_of_row (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I) (M : B.Models)
    (h : D.row.EndoscopicAubert x (B.duality M) s) :
    D.EndoscopicAubert x (B.duality M) s := by
  let E := D.E x s
  let G := (B.P x).group
  let H := E.split.pos.param.group
  let J := E.split.neg.param.group
  let z := B.tensorRatio G H J
  have hz : z ≠ 0 := div_ne_zero (PacketTable.corr_ne G)
    (mul_ne_zero (PacketTable.corr_ne H) (PacketTable.corr_ne J))
  have hm (f : B.S.Test G) (t : E.Tests) :
      (D.row.E x s).Matches f t ↔ E.Matches f (B.scale H z t.1, t.2) := by
    change D.transfer.matching G H J E.xi f (z • B.S.tensor t.1 t.2) ↔
      D.transfer.matching G H J E.xi f (B.S.tensor (B.scale H z t.1) t.2)
    rw [PacketTable.tensor_scale]
  intro v vp vn hp f hf
  have hrow := h v (z • vp) vn (by
    intro f' hf' t' ht'
    exact (hp f' hf' (B.scale H z t'.1, t'.2) ((hm f' t').mp ht')).trans
      (congrArg (· * B.S.realize _ vn ((D.choice x s).neg.atKey rfl t'.2).val)
        ((D.choice x s).pos.realize_atKey_scale z t'.1 vp)))
  refine ((PacketTable.scaleEquiv H hz).prodCongr
    (Equiv.refl (B.S.ConnectedTest J))).surjective.forall.mpr ?_
  intro t ht
  exact (hrow f hf t ((hm f t).mpr ht)).trans
    (congrArg (· * (B.duality M).realize (B.P (D.choice x s).neg.key) 0 vn
      ((D.choice x s).neg.atKey rfl t.2).val)
      ((D.choice x s).pos.duality_atKey_scale M z t.1 vp).symm)

end Scaling

/-- The component comparison gives the normalized induction identity for the
chosen cuts, including the full even orthogonal case. -/
theorem GeometricOperators.componentInduction
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : B.GeometricOperators.{u,v,w,i,g,r,o,g} F)
    (x : Key K) (s : A (B.P x).I) {P : Type} [Fintype P]
    (C : LocalGroup.Cuts.{g,max (g+1) r} (B.group x) (B.acting x s) P)
    (h : T.ComponentCuts x s C) : T.operators.models.Induction x s C := by
  by_cases ho : B.C.kind (B.P x).group = .evenO
  · exact orderedOrthogonal.{u,v,w,i,g,r,o,g} T x s ho C (h.2 ho)
  exact (orderedConnected.{u,v,w,i,g,max g r,o} (k := F)).2 T.operators x s ho C (h.1 ho)

namespace Transfers
open LocalGroup PrincipalCuts

private theorem OrderedCuts.geometry
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    (C : Y.GroupChart m) (hl : Y.LeviCharts.{u,v,w,i,g,r,o,a,g,z} F)
    (hg : Y.GridSpan) (hr : Y.Restriction F) (hc : ∀ p, Y.ClassDescent p F) :
    Y.TestGeometry := by
  obtain ⟨realizes, levi⟩ := orderedMatching.{u,v,w,i,g,r,o,a,g,z} OrderedOrbits.orderedOrbital
    Transfer.matching (F := F) Y
  have cosets (p) : Y.CosetDescent p :=
    orderedWeights Descent.strictOrbit orderedStrict Y p
      (orderedPartition Bifactor.leviBifactor Y p F (hc p))
  refine ⟨realizes C, ?_, orderedRestriction Bifactor.leviBifactor Y F hr, levi hl, hg,
    fun p => orderedCosets Jacquet.DeepLevel.deepCosets Y p (cosets p)⟩
  intro _ _ p
  right
  obtain ⟨b,_,_,_,_,_,hL,_⟩ := cosets p
  have hz : Y.Supported p 0 := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨T,_,hT,_⟩ := hL 0 hz
  exact ⟨b,0,T,hT⟩

end Transfers
end PacketTable

open PacketTable.Transfers

theorem orderedRealization : OrderedRealizationStatement.{u,v,w,i,g,r,o,a,l,z,j,k,m} := by
  intro F _ _ _ _ _ W _ _ L K n x _ _ B U T D Q ha he oc R Z kinds relabel cuts rows levis
    refs restriction classes
  rw [ha, he]
  suffices h : ∀ s, R.EndoscopicAubert x (B.duality T.operators.models) s from
    ⟨fun s => Q.table.endoscopicAubert_of_row x s _ (h s), h⟩
  intro s
  obtain ⟨X,V,q,C,mixed⟩ := (rows s).charts
  obtain ⟨A,hA⟩ := refs s
  have grid := (orderedRegular (Z s) C mixed).2 A (A.generated_of_productTests hA)
  have geom := (Z s).geometry C ((Z s).leviCharts_of_measured (levis s)) grid
    (restriction s) (classes s)
  obtain ⟨ambient,pos,neg⟩ := cuts s
  exact (Z s).endoscopicAubert rfl (geom.inputs
    ⟨orderedSupport, orderedDescent, orderedLifting, orderedImage, orderedDeep,
      Jacquet.deepTranslate⟩ orderedPacketSigns (L.presents K) oc (kinds s) (relabel s)
    T.operators.models (T.componentInduction _ _ _ ambient)
    (T.componentInduction _ _ _ pos) (T.componentInduction _ _ _ neg))

end Langlands.Endoscopy.Classification
