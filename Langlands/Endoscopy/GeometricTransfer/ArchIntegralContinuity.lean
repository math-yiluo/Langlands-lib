import Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
import Langlands.Endoscopy.GeometricTransfer.ArchStages
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Continuity of absolutely convergent orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold Topology ENNReal Uniformity
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

section Integral
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (R : X →ₗ[ℂ] (Y → ℂ))
  (h : ∀ f, Integrable (R f) ν)

/-- Integral of the absolute value of the orbit restriction. -/
def integralSeminorm (h : ∀ f, Integrable (R f) ν) : Seminorm ℝ X :=
  Seminorm.of (fun f => ∫ y, ‖R f y‖ ∂ν) (by
    intro f g
    rw [← integral_add (h f).norm (h g).norm]
    refine integral_mono (h (f + g)).norm ((h f).norm.add (h g).norm) fun y => ?_
    simp only [map_add, Pi.add_apply]
    exact norm_add_le _ _) (by
    intro c f
    simp only [R.map_smul_of_tower c f, Pi.smul_apply, norm_smul, integral_const_mul])

variable [TopologicalSpace X] [FirstCountableTopology X]
  (hc : ∀ y, Continuous fun f => R f y)

include hc in
theorem lowerSemicontinuous_integralSeminorm :
    LowerSemicontinuous (integralSeminorm ν R h) := by
  have he (x : X) : ENNReal.ofReal (integralSeminorm ν R h x) = ∫⁻ y, ‖R x y‖ₑ ∂ν :=
    ofReal_integral_norm_eq_lintegral_enorm (h x)
  have hl : LowerSemicontinuous (fun x => ENNReal.ofReal (integralSeminorm ν R h x)) := by
    simp_rw [he]
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    refine le_trans ?_ (lintegral_liminf_le' (f := fun f y => ‖R f y‖ₑ)
      (fun f => (h f).aestronglyMeasurable.enorm))
    exact lintegral_mono fun y => ((hc y).continuousAt.enorm.tendsto.liminf_eq).symm.le
  intro x a ha
  by_cases ha' : 0 ≤ a
  · exact (hl x (ENNReal.ofReal a) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha').mpr ha)).mono
      fun _ hi => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha').mp hi
  · exact Eventually.of_forall fun f => lt_of_lt_of_le (lt_of_not_ge ha')
      (apply_nonneg (integralSeminorm ν R h) f)

include hc in
theorem continuous_integrateForms [IsTopologicalAddGroup X] [BarrelledSpace ℝ X] :
    Continuous (integrateForms ν R h) := by
  have hp := (integralSeminorm ν R h).continuous_of_lowerSemicontinuous
    (lowerSemicontinuous_integralSeminorm ν R h hc)
  apply continuous_of_tendsto_nhds_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := integralSeminorm ν R h)
    (fun f => norm_integral_le_integral_norm (R f))
  simpa only [map_zero] using hp.tendsto 0

end Integral

section Weighted
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
  {B : Type*} [TopologicalSpace B] {p : G → B} (V : ArchTest.Space I G p)
  (A : TwistedSpace G G) (z : G) (w : G →* ℂˣ) (ν : Measure (LeftQuotient (A.centralizer z)))

omit [FiniteDimensional ℝ E] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] in
theorem continuous_restriction (q : LeftQuotient (A.centralizer z)) :
    Continuous[V.topology, _] (fun f => restriction A z w V.tests f q) := by
  let _ := V.topology
  induction q using Quotient.inductionOn with
  | _ x =>
    change Continuous fun f : V.tests => weightedOrbit A z le_rfl w f.val _
    unfold weightedOrbit
    split
    · exact (continuous_const (y := (w x : ℂ))).mul (V.continuous_value (A.conj x z))
    · exact continuous_const

theorem continuous_orbit (hc : ∀ K, @CompleteSpace (V.stage K) (V.stageUniform K))
    (h : ∀ f, Integrable (restriction A z w V.tests f) ν) :
    Continuous[V.topology, _] (integrateForms ν (restriction A z w V.tests) h) := by
  apply (V.continuous_iff _).mpr
  intro K
  let _ := V.stageUniform K
  let _ := V.stageTopology K
  let _ := V.stage_add K
  let _ := V.stage_smul K
  let _ := V.stage_firstCountable K
  let _ := hc K
  have : (𝓤 (V.stage K)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  let _ : BaireSpace (V.stage K) := by infer_instance
  let _ : BarrelledSpace ℝ (V.stage K) := BaireSpace.instBarrelledSpace
  let R := (restriction A z w V.tests).comp (V.stage K).subtype
  have hi (f : V.stage K) : Integrable (R f) ν := h f.val
  have hr (q : LeftQuotient (A.centralizer z)) : Continuous fun f => R f q := by
    let _ := V.topology
    exact (continuous_restriction V A z w q).comp (V.inclusion_continuous K)
  exact continuous_integrateForms (X := V.stage K) ν R hi hr

end Weighted

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

section Source
variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (h : SourceConverges D V)

local notation "A" => ArchTest.source 𝓘(ℝ, V) (rationalPoints G)

theorem continuous_source (hc : ∀ K, @CompleteSpace ((A).stage K) ((A).stageUniform K))
    (p : Regular α) : Continuous[(A).topology, _] (source D M V h p) := by
  let _ := (A).topology
  let _ := rationalPoint_locallyCompactSpace F G
  exact (continuous_orbit A (rationalTwist α) p.val D.ω (D.orbit p).ν hc (h p)).const_smul
    ((targetRoot p : ℂ) * index D M p)

end Source

section Target
variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W)
  (hc : ∀ K, @CompleteSpace ((aux S W).stage K) ((aux S W).stageUniform K))

include hc in
theorem continuous_individual (p : Regular φ) :
    Continuous[(aux S W).topology, _] (individual S W k p) := by
  let _ := (aux S W).topology
  let _ := rationalPoint_locallyCompactSpace F J
  exact (continuous_orbit (aux S W) (rationalTwist φ) p.val 1 (S.orbit p).ν hc (k p)).const_smul
    (Real.sqrt (absF (movingDet (adjointDifferential θ (E.project p.val)))) : ℂ)

include hc in
theorem continuous_stable (T : ∀ p : Regular φ, StableRepresentatives φ p) (p : Regular φ) :
    Continuous[(aux S W).topology, _] (stable S W k T p) := by
  let _ := (aux S W).topology
  change Continuous (fun f => stable S W k T p f)
  simp only [stable, LinearMap.sum_apply]
  exact continuous_finsetSum _ fun q _ => continuous_individual S W k hc q

end Target
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
