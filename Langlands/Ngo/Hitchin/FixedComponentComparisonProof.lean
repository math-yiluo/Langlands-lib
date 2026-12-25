import Langlands.Ngo.Hitchin.FixedComponentComparison
import Langlands.Ngo.Hitchin.UnitRestrictionProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.Hitchin.AdaptedLineFrames
import Langlands.Ngo.Hitchin.RegularFixedIso
import Langlands.Ngo.Hitchin.SmoothNorm

/-! # Evaluation on the marked component of a twisted cameral cover -/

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

/-- Adapted frames give the extension before the choice of component. Restricting
the evaluation to that component gives the comparison on its fixed group. -/
theorem fixedComponentComparison : FixedComponentComparisonStatement.{u,v,w,d} := by
  intro k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hg Θ _ _ τ α B δ E W P _ _ s hs
    Jc e he σ h D J₀ H₀ π rs F σ₀ hπ hsm haf Ω _ _ t a hreg
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Fr⟩ := AdaptedFrames.nonempty_of_curve X t rs a D hreg
  let v : TorusEvaluation X π P J₀ M a :=
    Fr.evaluation s E D e h he cameralDilation twistedTorusChart hs W
  have hv : v.RespectsDeck α F σ₀ hπ :=
    Fr.evaluation_respectsDeck s E D e h he cameralDilation twistedTorusChart hs W
  have hex : v.Extends H₀ :=
    Fr.evaluation_extends s E D e h he cameralDilation twistedTorusChart hs W
  refine ⟨v, hv, hex, ?_⟩
  intro z r L A ht Y J
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hg X.hom τ α B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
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
  refine ⟨hc, hiso, hJ, hJs, hH, ?_, ?_⟩
  · intro hn
    apply Q.fixedGroup_smooth a'
    let f := (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ Y.hom.appTop
    let g : Ω →+* Γ(Y.left, ⊤) := f.hom
    simpa only [map_natCast] using hn.map g
  · intro hf hur
    exact A.fixedGroup_finiteEtaleSections α U C b Q hcurve

end Langlands.Ngo.Hitchin
