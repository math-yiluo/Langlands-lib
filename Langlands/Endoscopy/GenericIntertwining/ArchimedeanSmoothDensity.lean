import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.HarishChandraSpaceDense

/-! # Smooth density of an invariant subspace dense in the Hilbert norm -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth

open Langlands.RealReductive Langlands.Analysis HilbertSmooth MeasureTheory Filter
open _root_.Topology
open scoped _root_.Topology

universe u v b

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  (π : HilbertRepresentation.{v,b} G)

local notation "V" => HilbertSmooth R π
local notation "iV" => derivative R π []

/-- The smooth action bundled with its continuity for integration. -/
def smoothAction : G →* (V →L[ℂ] V) where
  toFun g := ⟨action R π g, (continuous_action R π).comp (continuous_const.prodMk continuous_id)⟩
  map_one' := ContinuousLinearMap.ext fun x => by
    change action R π 1 x = x
    rw [map_one]; rfl
  map_mul' g h := ContinuousLinearMap.ext fun x => by
    change action R π (g * h) x = action R π g (action R π h x)
    rw [map_mul]; rfl

private theorem mem_closure_from_coordinates (D : Submodule ℂ V)
    (hd : Dense (iV '' (D : Set V))) (T : V → V)
    (ht : ∀ w : List R.lieAlgebra, ∃ f : C(π.Space, π.Space),
      ∀ z, derivative R π w (T z) = f (iV z))
    (hs : ∀ z ∈ D, T z ∈ D.topologicalClosure) (x : V) : T x ∈ D.topologicalClosure := by
  choose f hf using ht
  let F := fun z w => f w z
  have hc : Continuous F := continuous_pi fun w => (f w).continuous
  have h (z : V) : F (iV z) = coordinates R π (T z) := funext fun w => (hf w z).symm
  have hclosed := D.isClosed_topologicalClosure.closure_eq
  rw [← SetLike.mem_coe, ← hclosed,
    (isEmbedding_coordinates R π).isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, ← h]
  refine closure_mono ?_ (image_closure_subset_closure_image hc (Set.mem_image_of_mem F (hd (iV x))))
  rintro _ ⟨_, ⟨z,hz,rfl⟩,rfl⟩
  exact ⟨T z, hs z hz, (h z).symm⟩

set_option maxHeartbeats 1200000 in
/-- Hilbert density of an invariant subspace of smooth vectors implies smooth density. -/
theorem dense_of_invariant (D : Submodule ℂ V) (hd : Dense (iV '' (D : Set V)))
    (hinv : ∀ g : G, ∀ z ∈ D, action R π g z ∈ D) : Dense (D : Set V) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  let : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace V := (AddMonoidHom.isUniformInducing_of_isInducing
    (isEmbedding_coordinates R π).isInducing).completeSpace
      (isClosedEmbedding_coordinates R π).isClosed_range.isComplete
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace R.maximalCompact := RealReductiveGroup.maximalCompactMeasurableSpace R
  have : BorelSpace R.maximalCompact := ⟨rfl⟩
  have : T2Space G := R.isEmbedding.t2Space
  have : LocallyCompactSpace Aˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace G := R.isClosedEmbedding.locallyCompactSpace
  let μ : Measure G := Measure.haar
  let ν : Measure R.maximalCompact := R.maximalCompactHaar
  let j : G →* A := (Units.coeHom A).comp R.toUnits
  let ι : R.maximalCompact →* G := R.maximalCompact.subtype
  let σ := smoothAction R π
  have hσ : Continuous fun p : G × V => σ p.1 p.2 := continuous_action R π
  have hι : Continuous ι := continuous_subtype_val
  have hk : Continuous fun p : R.maximalCompact × V => (σ.comp ι) p.1 p.2 :=
    hσ.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  have hji : IsInducing j := Units.isOpenEmbedding_val.isInducing.comp R.isEmbedding.isInducing
  have hj := hji.continuous
  have hjp : ∀ C : Set A, IsCompact C → C ⊆ {a | IsUnit a} → IsCompact (j ⁻¹' C) := by
    intro C hC hu
    have hC' : IsCompact ((Units.val : Aˣ → A) ⁻¹' C) := by
      rw [Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff]
      · exact hC
      · exact fun a ha => hu ha
    exact R.isClosedEmbedding.isCompact_preimage hC'
  let T (F : A → ℂ) (c : C(R.maximalCompact, ℂ)) (z : V) :=
    compactAverage ν (σ.comp ι) c (gardingVector μ σ j F z)
  have base (F : A → ℂ) (hF : IsGardingTest F) (c : C(R.maximalCompact, ℂ)) :
      ∃ f : C(π.Space, π.Space), ∀ z, iV (T F c z) = f (iV z) := by
    have hu : Continuous fun p : G × π.Space => π.action p.1 p.2 := π.continuous_action
    have hv : Continuous fun p : R.maximalCompact × π.Space => (π.action.comp ι) p.1 p.2 :=
      hu.comp ((hι.comp continuous_fst).prodMk continuous_snd)
    have hg : Continuous (gardingVector μ π.action j F) := by
      refine continuous_weakIntegral_of_continuous_uncurry (μ := μ)
        (F := fun z g => F (j g) • π.action g z) (hjp _ hF.2.1 hF.2.2) ?_ ?_
      · intro z g h
        rw [image_eq_zero_of_notMem_tsupport (show j g ∉ tsupport F from h), zero_smul]
      · exact (hF.1.continuous.comp (hj.comp continuous_snd)).smul (hu.comp continuous_swap)
    refine ⟨⟨_, (compactAverageCLM ν hv c).continuous.comp hg⟩, fun z => ?_⟩
    have hG := (hF.hasWeakIntegral (μ := μ) hσ hj hjp z).map iV
    have hK := (hasWeakIntegral_compactAverage (μ := ν) hk c (gardingVector μ σ j F z)).map iV
    simp only [map_smul, show ∀ g x, iV (σ g x) = π.action g (iV x) from fun _ _ => rfl] at hG
    simp only [MonoidHom.comp_apply, map_smul,
      show ∀ g x, iV (σ g x) = π.action g (iV x) from fun _ _ => rfl, ← hG.weakIntegral_eq] at hK
    exact hK.weakIntegral_eq.symm
  have words (w : List R.lieAlgebra) (F : A → ℂ) (hF : IsGardingTest F)
      (c : C(R.maximalCompact, ℂ)) :
      ∃ f : C(π.Space, π.Space), ∀ z, derivative R π w (T F c z) = f (iV z) := by
    induction w using List.reverseRecOn generalizing F c with
    | nil => exact base F hF c
    | append_singleton w X ih =>
      let b := Module.finBasis ℝ A
      let d := fun i => c * adjointCoord j ι (hj.comp hι) (-(X : A)) i
      have hX (z : V) : operator R π X (T F c z) =
          ∑ i, T (leftDeriv (b i) F) (d i) z := by
        have he : ∀ t : ℝ, j (R.exp (t • X)) = NormedSpace.exp (t • (X : A)) := by
          intro t
          rw [show j = _ from (rfl : j = (Units.coeHom A).comp R.toUnits), MonoidHom.comp_apply,
            Units.coeHom_apply, R.coe_toUnits_exp]
          rfl
        exact tendsto_nhds_unique (tendsto_action R π X (T F c z))
          (tendsto_compactAverage_gardingVector (μ := μ) (ν := ν) ι hσ hj hjp hι hF
            (e := fun t => R.exp (t • X)) he c z)
      choose f hf using fun i => ih _ (hF.leftDeriv (b i)) (d i)
      refine ⟨∑ i, f i, fun z => ?_⟩
      rw [← derivative_operator, hX, map_sum, ContinuousMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hf i z
  have hi (g : G) : ∀ z ∈ D.topologicalClosure, σ g z ∈ D.topologicalClosure := by
    intro z hz
    exact Set.MapsTo.closure (f := σ g) (show Set.MapsTo (σ g) (D : Set V) D from hinv g)
      (σ g).continuous hz
  intro x
  refine closure_minimal ?_ isClosed_closure (mem_closure_gardingVector (μ := μ) hσ hji hjp x)
  rintro _ ⟨F, hF, rfl⟩
  refine closure_minimal ?_ isClosed_closure (mem_closure_compactAverage_isLeftFinite (μ := ν)
    hk (exists_isLeftFinite_ne_maximalCompact R) _)
  rintro _ ⟨c, _, rfl⟩
  refine mem_closure_from_coordinates R π D hd (T F c) (fun w => words w F hF c) ?_ x
  intro z hz
  refine compactAverage_mem hk D.topologicalClosure D.isClosed_topologicalClosure
    (fun k => hi (ι k)) c ?_
  exact (hF.hasWeakIntegral (μ := μ) hσ hj hjp z).mem_of_ae_mem _ D.isClosed_topologicalClosure
    (Eventually.of_forall fun g => D.topologicalClosure.smul_mem _ (hi g z (D.le_topologicalClosure hz)))

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth
