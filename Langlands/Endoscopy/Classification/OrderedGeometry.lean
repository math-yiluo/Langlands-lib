import Langlands.Endoscopy.Classification.OrderedComponentProof
import Langlands.Endoscopy.Classification.OrderedCosetsProof
import Langlands.Endoscopy.Classification.OrderedDeepProof
import Langlands.Endoscopy.Classification.OrderedDescentProof
import Langlands.Endoscopy.Classification.OrderedImageProof
import Langlands.Endoscopy.Classification.OrderedLiftingProof
import Langlands.Endoscopy.Classification.OrderedMatchingProof
import Langlands.Endoscopy.Classification.OrderedOrbitalProof
import Langlands.Endoscopy.Classification.OrderedProjectionProof
import Langlands.Endoscopy.Classification.OrderedStrictProof
import Langlands.Endoscopy.Classification.OrderedSupportProof
import Langlands.Endoscopy.Classification.OrderedWeightsProof
import Langlands.Endoscopy.Classification.SwapDescent
import Langlands.Representation.Jacquet.DeepTranslateProof
import Langlands.Representation.Jacquet.DeepCosetsProof

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet LocalGroup SimultaneousTransfer PrincipalCuts
universe u v w i g r o a b z d

theorem orderedCriteria : OrderedCriteria.{u,v,w,i,g,r,o,a} :=
  ⟨orderedSupport, orderedDescent, orderedLifting, orderedImage, orderedDeep, Jacquet.deepTranslate⟩

namespace OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

theorem outerRadicals_of_cosets (h : ∀ p, Y.CosetDescent p) : Y.OuterRadicals := by
  intro _ _ p
  right
  obtain ⟨b,_,_,_,_,_,hL,_⟩ := h p
  have hz : Y.Supported p 0 := fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨T,_,hT,_⟩ := hL 0 hz
  exact ⟨b,0,T,hT⟩

theorem testGeometry_of_cosets
    (hr : Y.Realizes) (hm : Y.MeasuredDescent) (hl : Y.LeviMatches) (hg : Y.GridSpan)
    (hc : ∀ p, Y.CosetDescent p) : Y.TestGeometry :=
  ⟨hr,Y.outerRadicals_of_cosets hc,hm,hl,hg,fun p => orderedCosets Jacquet.DeepLevel.deepCosets Y p (hc p)⟩

theorem testGeometry_of_weights
    (hs : Descent.StrictOrbitStatement.{g,g}) (ht : Transfer.MatchingStatement.{b})
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    (C : Y.GroupChart m) (hl : Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F)
    (hm : Y.MeasuredDescent) (hg : Y.GridSpan) (hw : ∀ p, Y.WeightDescent p) : Y.TestGeometry := by
  obtain ⟨hr,hl'⟩ := orderedMatching.{u,v,w,i,g,r,o,a,b,z} OrderedOrbits.orderedOrbital ht
    (F := F) Y
  exact Y.testGeometry_of_cosets (hr C) hm (hl' hl) hg
    fun p => orderedWeights hs orderedStrict Y p (hw p)

theorem testGeometry_of_projection
    (hs : Descent.StrictOrbitStatement.{g,g}) (ht : Transfer.MatchingStatement.{b})
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (Z : LocalFamily.{b,d} F) (laws : DescentLaws.{b}) (e : Z.Ell)
    (C : Y.GroupChart (Z.main e)) (hl : Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F)
    (cover : ∀ u, ∃ f, B.S.Support (B.P x) s f ∧ C.classes.SourceTest f u)
    (hd : Y.DenseRows) (hi : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws))
    (hg : Layers.GeneratedAt (F := Z.diagram laws) e
      (Set.range (fun t => (Z.Y (Z.top e)).tests.classOf (C.target t))))
    (hm : Y.MeasuredDescent) (hw : ∀ p, Y.WeightDescent p) : Y.TestGeometry :=
  Y.testGeometry_of_weights hs ht C hl hm
    (orderedProjection OrderedOrbits.orderedOrbital ht Z laws e Y C cover hd hi hg) hw

end OrderedCuts
end Langlands.Endoscopy.Classification.PacketTable.Transfers
