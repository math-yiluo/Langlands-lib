import Langlands.Ngo.Hitchin.TwistedPicardStrata
import Langlands.Ngo.Hitchin.HitchinPicardStrataProof
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.Hitchin.WeylDeck
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Picard strata for the twisted Chevalley bundle: proof

The twisted cover, its Weyl action and the outer frame satisfy the
hypotheses of `HitchinPicardStrataStatement` after base change to the
geometric curve; the conclusion is then that statement's conclusion,
preceded by the invariance and deck compatibility of the pulled back chart.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w e

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

set_option maxHeartbeats 1600000 in
/-- Transport the geometry of the twisted Chevalley bundle to the geometric
curve and apply `hitchinPicardStrata` with the Weyl group, the outer group
and the action `weylAction α`. -/
theorem twistedPicardStrata : TwistedPicardStrataStatement.{u, v, w, e} := by
  intro k₀ _ X₀ _ _ _ D M _ _ _ I _ N _ _ _ R _ Δ hk Θ _ _ τ α U d E W P₀ _ _ _ s hs
    C₀ rs₀ π₀ Z₀ σ₀ A₀ _ _ e₀ J₀ J₀' _ _ _ i₀ H₀ hH₀ hi₀ k _ _ b _ _ X _ _ hX q h
    A C p rs a J J' i π σ P Z H K _ _ _ ρ W₀ formulas rigid a₀ c₀ c
  -- The untwisted cover is finite, flat and surjective, and étale over the
  -- regular open; the line twist inherits these properties.
  obtain ⟨_, _, _, _⟩ := toralTwistCover k₀ R Δ hk X₀.hom τ α U
  -- Simple transitivity of the twisted Weyl group on regular lifts.
  have hst₀ : SimplyTransitiveOver X₀ rs₀ π₀ σ₀ :=
    twistedWeylTorsor X₀ E D W (toralTwistTorsor k₀ R Δ hk X₀.hom τ α U W)
  -- Base change to the geometric curve, including the deck compatibility
  -- of the pulled back chart.
  obtain ⟨_, _, _, _, hst, hπ, hresp⟩ :=
    torusChartBaseChange X₀ X q rs₀ π₀ σ₀ (W.twistedAction_invariant E D) hst₀
  have hH : H.RespectsDeck α Z σ hπ := hresp α Z₀ H₀ hH₀
  -- The full group is geometrically connected over the regular open.
  have : Surjective (π₀.left ∣_ rs₀) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip inferInstance
  have : GeometricallyConnected (J₀.X.hom ∣_ rs₀) := H₀.geometricallyConnected
  -- Finiteness and étaleness of the pulled back Weyl group and outer frame.
  have : IsFinite W.group.X.hom := W.finite
  have : Etale W.group.X.hom := W.etale
  have : IsFinite ((GroupScheme.baseChange q).obj W.group).X.hom :=
    inferInstanceAs (IsFinite (pullback.snd W.group.X.hom q))
  have : Etale ((GroupScheme.baseChange q).obj W.group).X.hom :=
    inferInstanceAs (Etale (pullback.snd W.group.X.hom q))
  have : IsFinite P.hom := inferInstanceAs (IsFinite (pullback.snd P₀.hom q))
  have : Etale P.hom := inferInstanceAs (Etale (pullback.snd P₀.hom q))
  have : Surjective P.hom := inferInstanceAs (Surjective (pullback.snd P₀.hom q))
  -- The deck sections of the universal frame split, also after base change.
  have hZ : Z.IsSplitting := (W.deckSections_isSplitting s hs).pullback q
  -- The order of the Weyl group is a unit in the ground field, hence in `k`.
  have hW : IsUnit (Nat.card R.weylGroup : k) := by
    have hu := ((weylOrderUnit k₀ I M N R Δ hk).2).map (Spec.preimage b).hom
    rwa [map_natCast] at hu
  exact ⟨hπ, hH, hitchinPicardStrata k₀ X₀ C₀ rs₀ A₀ e₀ J₀ J₀' i₀ hi₀ k b X hX q h
    _ π _ σ hπ hst R.weylGroup Θ (weylAction α) P Z hZ hW I M N R H ρ K W₀
    (formulas hπ hH) rigid⟩

end Langlands.Ngo.Hitchin
