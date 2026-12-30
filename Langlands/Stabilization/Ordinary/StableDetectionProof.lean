import Langlands.Stabilization.Ordinary.HeightConvergence
import Langlands.Stabilization.Ordinary.HeightRowsAmbient
import Langlands.Stabilization.Ordinary.HeightRowsReduction

/-! # Detection of stable nullity by ordinary height rows -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Filter Topology MeasureTheory
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy
open Langlands.Stabilization.Geometric Langlands.QuotientIntegration
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.HeightRows

open Slice OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Comparison
variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
  (T : TransferSetup R ζ) (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V)
  (b : T.target.Target) (g : T.target.At V)

/-- On the height domain the unweighted sum can be integrated using the ambient test. -/
theorem target_sum_eq_jointSum
    (f : (∀ v : V, ((T.target v.val).C ()).points) → ℂ)
    (he : ∀ x (hx : x ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index)),
      targetRealize T V harch g ⟨_, ⟨x, hx⟩⟩ = f x)
    (s : ∀ v : V, (T.target v.val).Reg ())
    (hd : (TargetTuple.points T V (fun v => ⟨(), s v⟩)).2 ∈
      T.central.torus.domain V (TargetTuple.points T V (fun v => ⟨(), s v⟩)).1) :
    (∑ r ∈ targetReps T V b (fun v => ⟨(), s v⟩),
      targetClassical T V b r (targetRealize T V harch g)) =
      jointSum V b (fun _ => ()) f s := by
  symm
  unfold jointSum
  let a (r : Transversal V b (fun _ => ()) s) : TargetTuple T V := fun v => ⟨(), (r v).val⟩
  refine Finset.sum_bij (fun r _ => a r) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_image.mpr ⟨fun v => (r v).val,
      Fintype.mem_piFinset.mpr (fun v => (r v).property), rfl⟩
  · intro r _ u _ h
    funext v
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj (congrFun h v)).2
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨fun v => ⟨r v, Fintype.mem_piFinset.mp hr v⟩, Finset.mem_univ _, rfl⟩
  · intro r _
    unfold jointIntegral targetClassical
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have h := targetConj_domain T V harch b s (fun v => (r v).val) hd
      (fun v => (r v).property) y
    dsimp only [extendDomain]
    split
    · exact (he _ h).symm
    · rename_i hneg
      exact False.elim (hneg h)

end Comparison

/-- Vanishing on relevant rows implies stable nullity on the height domain. -/
theorem stableDetection : StableDetectionStatement := by
  intro F _ _ S d Z R ζ T D V harch tests B N _ hd hc hσ hN g φ hφ hg
  refine stableDetection_of_tendsto D V harch hd g ?_ N hN hφ hg
  intro s t ht hs heq hdomain
  obtain ⟨f, hf, he, hK⟩ := exists_targetAmbient T V harch g
  have hclosed (v : V) (r : (T.target v.val).Reg ()) : IsClosedEmbedding (orbit r) :=
    regular_closedEmbedding T.aux.H (v := v.val) (j := T.aux.localIndex v.val) r.property
  have h := tendsto_jointSum V D.stable (fun _ => ()) hc hσ hclosed f hf hK s t ht hs
  rw [target_sum_eq_jointSum T V harch D.stable g f he s hdomain]
  exact h.congr (fun n =>
    (target_sum_eq_jointSum T V harch D.stable g f he (t n)
      (tuple_domain_of_height T V harch s (t n) hdomain (heq n))).symm)

end Langlands.Stabilization.Ordinary.HeightRows
