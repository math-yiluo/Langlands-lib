import Langlands.Ngo.Hitchin.TameComponentDiscs
import Langlands.Ngo.Hitchin.CameralPicardDiscsFixed
import Langlands.Ngo.Hitchin.DiscNormalizationProof
import Langlands.Ngo.Hitchin.ComponentPresentationProof
import Langlands.Ngo.Hitchin.GenericDiscComparisonProof
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.TameInertiaNormProof
import Langlands.Ngo.Hitchin.UnitRestrictionProof
import Langlands.Ngo.Hitchin.UnitInterpolation
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.Hitchin.SmoothNorm

/-! # Comparing the fixed map on the curve and the discs under tame inertia -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

theorem tameComponentDiscs : TameComponentDiscsStatement.{u,v,w,d} := by
  intro k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hg Θ _ _ τ α B δ E W P _ _ s hs
    Jc e he σ h D J₀ H₀ π rs F σ₀ hπ hsm haf Ω _ _ t a hr hreg Fr v hv
  have hex : v.Extends H₀ :=
    Fr.evaluation_extends s E D e h he cameralDilation twistedTorusChart hs W
  refine ⟨hex, ?_⟩
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro z r L A ht Y J
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hg X.hom τ α B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Flat π.left := twistedMap_flat E.cover_equivariant D
  have : IsFinite A.ν := A.normal.1
  have := A.noeth
  have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
  have : IsNoetherian (Over.mk t).left := inferInstanceAs (IsNoetherian (Spec (.of Ω)))
  have : IsNoetherian (splitCameralCover X P π a).left :=
    stacks_isNoetherian_of_locallyOfFiniteType
      ((splitCameralCover X P π a).hom ≫ projection X (Over.mk t))
  have hcurve := A.curve ht
  have := hcurve.finite
  have := hcurve.flat
  have := hcurve.presentation
  obtain ⟨G, hafG, hsmG, ⟨U⟩⟩ := UnitRestriction.unitRestrictionStatement_holds A.projection.left
  refine ⟨hcurve, G, hafG, hsmG, U, ?_⟩
  intro I' _ _ b C Q a' H T j
  have hc : U.IsChartMap (R := R) A.toSplit C b H₀ (j ≫ Q.fixedInclusion a') :=
    A.isChartMap_fixedMap α U C b Q hv H₀ hex
  have htrans : SimplyTransitiveOver X rs π σ₀ :=
    twistedWeylTorsor X E D W (toralTwistTorsor k R β hg X.hom τ α B W)
  have hiso := A.isIso_regular_of_chartMap α U C b Q H₀ htrans
    (W.deckSections_isSplitting s hs) ht j hc
  have hJ : IsAffineHom J.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback J₀.X.hom a.left) haf
  have hJs : Smooth J.X.hom := centralizer_smooth X J₀ a
  have hH : IsAffineHom H.X.hom := Q.fixed_affine a'
  have hW : IsUnit (Nat.card R.weylGroup : Ω) := by
    simpa only [map_natCast] using (weylOrderUnit k I M N R β hg).2.map (Spec.preimage t).hom
  have hi (g : L.2) (K : Type u) [Field K] [IsAlgClosed K]
      (y : Spec (.of K) ⟶ ComponentDeck.part A.point) (hy : y ≫ (A.deck g).asIso.hom.left = y) :
      g ^ Nat.card R.weylGroup = 1 := by
    apply Subtype.ext
    refine MarkedSplitCameralProof.fixed_pow X a π F σ₀ hπ (W.deckSections_isSplitting s hs) g.val
      ⟨K, inferInstance, inferInstance, y ≫ A.toSplit, ?_, Set.subset_univ _⟩
    rw [Category.assoc, ← A.deck_comm g, ← Category.assoc, hy]
  have hW' : IsUnit (Nat.card R.weylGroup : Γ(Y.left, ⊤)) := by
    let f : Ω →+* Γ(Y.left, ⊤) := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ Y.hom.appTop).hom
    simpa only [map_natCast] using hW.map f
  have := U.geometricallyConnected
  let ρ := (cameralRepresentation α).comp L.2.subtype
  have hHs : Smooth H.X.hom := TameInertia.induced_fixed_smooth U A.deck C b ρ Q _ hW' hi
  refine ⟨hc, hiso, hJ, hJs, hH, hHs, tameInertiaNorm Y U A.deck C b ρ Q _ hW hi, ?_, ?_⟩
  · refine cameralPicardDiscsOfGeneric β hg E a j hreg hJ hH hJs hHs hiso ?_
    exact SplitComponent.hasGenericDiscComparisons_fixedMap E D h s e Fr he cameralDilation
      twistedTorusChart hs W A U C b Q discNormalization SplitComponent.componentPresentation
      hg htrans ht hreg hr hv
  · intro hf hur
    exact A.fixedGroup_finiteEtaleSections α U C b Q hcurve

end Langlands.Ngo.Hitchin
