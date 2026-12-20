import Langlands.Ngo.Hitchin.TwistedPointedStrata
import Langlands.Ngo.Hitchin.ToralSpacePresentationProof
import Langlands.Ngo.Hitchin.CameralConnectedProof
import Langlands.Ngo.Hitchin.CameralNormalizationProof
import Langlands.Ngo.Hitchin.DeckSplitting
import Langlands.Ngo.Hitchin.DeltaExtensionProof
import Langlands.Ngo.Hitchin.DeltaFreeDeckProof
import Langlands.Ngo.Hitchin.PointedIrreducibleProof
import Langlands.Ngo.Hitchin.PointedMaximalProof
import Langlands.Ngo.Hitchin.PointedMonodromyProof
import Langlands.Ngo.Hitchin.PointedStratificationProof
import Langlands.Ngo.Hitchin.PointedTopDefectProof
import Langlands.Ngo.Hitchin.PointedTorsorProof
import Langlands.Ngo.Hitchin.SmoothCameralNonemptyProof
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistTorsorProof

/-! # The greatest stratum of the twisted pointed Hitchin base -/

set_option autoImplicit false
universe u v w z

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

set_option maxHeartbeats 2000000 in
/-- The greatest stratum of the twisted pointed Hitchin base has maximal label and zero defect. -/
theorem twistedPointedStrata : TwistedPointedStrataStatement.{u, v, w, z} := by
  intro k _ _ X _ _ _ hproj D hD M _ _ _ I _ N _ _ _ R _ b hk Θ _ _ τ α B d E W
    P _ _ _ _ s hs hC A _ _ e
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs σ hπ F a U c Δ H
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R b hk X.hom τ α B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Flat π.left := twistedMap_flat E.cover_equivariant D
  have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
  have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
  have := W.finite
  have := W.etale
  have hσ := twistedWeylTorsor X E D W (toralTwistTorsor k R b hk X.hom τ α B W)
  have hF : F.IsSplitting := W.deckSections_isSplitting s hs
  have hW := (weylOrderUnit k I M N R b hk).2
  refine ⟨cameralDeltaExtensionInvariant _ X A _ _ π rs W.group σ hπ a R.weylGroup Θ
    (weylAction α) P F M (deckCharacterAction α), ?_, ?_⟩
  · obtain ⟨Y, p, V, hV, hsep, hft, hqc, -, -, hbij⟩ :=
      (cameralNormalizationRepresentability k X hproj A _ _ π rs W.group σ hπ a).2
    exact ⟨Y, p, V, hV, hsep, hft, hqc, hbij⟩
  intro x r hr m T f δ
  obtain ⟨hT, hrs⟩ := toralSpacePresentation k R b hk X.hom E P ⟨s⟩ D
  obtain ⟨hfin, het, hsur, hiso, hf, -⟩ :=
    PointedTorsorProof.pointedTorsor X A _ _ π rs W.group σ hπ hσ a m
  obtain ⟨hsm, hirr⟩ := pointedIrreducible k X D hD _ _ hT hC π inferInstance rs hrs A e
    x.left (Over.w x)
  refine ⟨hfin, het, hsur, hiso, hf, hsm, hirr, ?_⟩
  intro Y p V hV g
  have hstr := pointedStratification k X hproj A _ _ π rs W.group σ hπ a m Y p V hV
  refine ⟨hstr.2.2.2.2.1, ?_⟩
  intro S
  have hδ := deltaConstantOnStrataFreeDeck k X hproj A _ _ π rs W.group σ hπ a m
    R.weylGroup Θ (weylAction α) P F M (deckCharacterAction α) hW.ne_zero hF.deck_free
  refine ⟨hδ.2 Y p V hV S, pointedMonodromy k X hproj A _ _ π rs W.group σ hπ hσ
    R.weylGroup Θ (weylAction α) P F hF hW a x r hr Y p V hV S, ?_⟩
  intro L hL
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let O := genericallyRegular X rs a ⊓ smoothCameralOpen X π a
  have hO : (O : Set A.left).Nonempty := by
    obtain ⟨_, t, ht, ht'⟩ := smoothCameralNonempty k X D hD R b hk E hC A e
    exact ⟨t, ht, ht'⟩
  have hgood (q : Parameter X (E.twistedBase D) (Over.mk (𝟙 (Spec (.of k)))))
      (hq : (classify X e q).left (IsLocalRing.closedPoint k) ∈ O) :
      Smooth ((cameralCover X π q).hom ≫ (family X _).hom ≫ X.hom) ∧
      ConnectedSpace (splitCameralCover X P π q).left := by
    refine ⟨smooth_cameral_of_mem X π q e hq.2, ?_⟩
    have hreg : IsLocalRing.closedPoint k ∈ genericallyRegular X rs q := by
      rw [← evaluation_classify X e q, genericallyRegular_pullback]
      exact hq.1
    exact (cameralConnected k X D hD R b hk E P ⟨s⟩ q hreg).2
  obtain ⟨i, hi, hLi⟩ := (pointedMaximal k X D hD Θ τ k M I N R X.hom α B d E W
    hT _ hC π rs hrs σ hπ (fun _ => W.twistedAction_chart E D) Θ (weylAction α)
    P F s (W.deckSections_coord s hs) A e x r hr O hO hgood S.strata L hL).2
  exact ⟨i, hi, hLi, (pointedTopDefect k X hproj D hD _ _ hC π rs hrs A e x O hO
    (fun q hq => (hgood q hq).1) W.group σ hπ R.weylGroup Θ (weylAction α)
    P F M (deckCharacterAction α) Y p V hV S i hi).2⟩

end Langlands.Ngo.Hitchin
