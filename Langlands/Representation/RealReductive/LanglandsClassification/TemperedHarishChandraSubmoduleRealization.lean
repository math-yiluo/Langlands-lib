import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.HilbertRepresentationTransport
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleHarishChandraSubmoduleRealization
import Mathlib.Algebra.Module.Shrink
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.Logic.Small.Basic

/-! # Tempered realizations of irreducible Harish-Chandra submodules -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w' z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem isTempered_of_isometricEmbedding [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}
    {H : HilbertRepresentation.{v, w} G} {π : HilbertRepresentation.{v, w'} G}
    (i : H.Space →ₗᵢ[ℂ] π.Space)
    (hi : ∀ g x, i (H.action g x) = π.action g (i x)) (h : IsTempered R π μ) :
    IsTempered R H μ := by
  refine ⟨?_, fun p hp a ha b hb => ?_⟩
  · intro g a b
    calc
      ⟪H.action (g : G) a, H.action (g : G) b⟫_ℂ =
          ⟪i (H.action (g : G) a), i (H.action (g : G) b)⟫_ℂ := (i.inner_map_map _ _).symm
      _ = ⟪π.action (g : G) (i a), π.action (g : G) (i b)⟫_ℂ := by rw [hi, hi]
      _ = ⟪i a, i b⟫_ℂ := h.1 g _ _
      _ = ⟪a, b⟫_ℂ := i.inner_map_map _ _
  · have ha' := mem_kFiniteVectors_of_intertwining i.toLinearMap hi ha
    have hb' := mem_kFiniteVectors_of_intertwining i.toLinearMap hi hb
    have hCoeff : (fun g : R.zeroGroup => ⟪a, H.action (g : G) b⟫_ℂ) =
        fun g : R.zeroGroup => ⟪i a, π.action (g : G) (i b)⟫_ℂ := by
      funext g
      rw [← hi, i.inner_map_map]
    rw [hCoeff]
    exact h.2 p hp _ ha' _ hb'

include R in
private theorem small_space_of_isIrreducible (H : HilbertRepresentation.{v, w} G)
    (hH : H.IsIrreducible) : Small.{0} H.Space := by
  let : SecondCountableTopology G := R.secondCountableTopology
  let : TopologicalSpace.SeparableSpace H.Space :=
    separableSpace_of_isTopologicallyIrreducible H.continuous_action hH
  let : Nontrivial H.Space := hH.1
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H.Space
  apply small_of_injective (f := fun x (n : ℕ) => dist x (s n))
  intro x y heq
  have hDist : (fun t => dist x t) = fun t => dist y t :=
    hs.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
      (funext fun n => congrFun heq n)
  exact dist_eq_zero.mp (by simpa only [dist_self] using congrFun hDist y)

/-- An irreducible Harish-Chandra submodule of an admissible unitary tempered
representation has a tempered Hilbert realization in any carrier universe. -/
def TemperedHarishChandraSubmoduleRealizationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (π : HilbertRepresentation.{v, w} G),
    IsAdmissibleLC π.action R.maximalCompact → π.IsUnitary → IsTempered R π μ →
    let M := GKModule.ofRepresentation π.toFrechet
      (harishChandraKAction R π.toFrechet) (harishChandraLieAction R π.toFrechet)
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)
    ∀ (X : GKModule.{u, v, w'} R), X.IsIrreducible →
      ∀ f : X.Space →ₗ[ℂ] M.Space, X.IsIntertwiner M f → Function.Injective f →
      ∃ σ : HilbertRepresentation.{v, z} G,
        let Y := GKModule.ofRepresentation σ.toFrechet
          (harishChandraKAction R σ.toFrechet) (harishChandraLieAction R σ.toFrechet)
          (isHarishChandraModuleOf_harishChandra R σ.toFrechet)
        σ.IsIrreducible ∧ IsTempered R σ μ ∧ X.IsEquivalent Y

set_option maxHeartbeats 600000 in
theorem temperedHarishChandraSubmoduleRealization :
    TemperedHarishChandraSubmoduleRealizationStatement.{u, v, w, w', z} R := by
  intro _ _ μ π hAdm hU hTemp M X hX f hf hfInj
  obtain ⟨H, i, hH, _, hi, ⟨e, he⟩⟩ :=
    irreducibleHarishChandraSubmoduleRealization (R := R) π hAdm hU X hX f hf hfInj
  have hHTemp := isTempered_of_isometricEmbedding i hi hTemp
  let : Small.{0} H.Space := small_space_of_isIrreducible (R := R) H hH
  let : Small.{z} H.Space := small_lift.{w, z, 0} H.Space
  let E := Shrink.{z} H.Space
  let l : E ≃ₗ[ℂ] H.Space := Shrink.linearEquiv ℂ H.Space
  let : InnerProductSpace ℂ E :=
    { toNormedSpace := inferInstance
      inner := fun x y => ⟪l x, l y⟫_ℂ
      norm_sq_eq_re_inner := fun x => InnerProductSpace.norm_sq_eq_re_inner (l x)
      conj_inner_symm := fun x y => InnerProductSpace.conj_inner_symm (l x) (l y)
      add_left := fun x y t => by
        change ⟪l (x + y), l t⟫_ℂ = ⟪l x, l t⟫_ℂ + ⟪l y, l t⟫_ℂ
        rw [l.map_add, inner_add_left]
      smul_left := fun x y c => by
        change ⟪l (c • x), l y⟫_ℂ = (starRingEnd ℂ) c * ⟪l x, l y⟫_ℂ
        rw [l.map_smul, inner_smul_left] }
  let L : E ≃ₗᵢ[ℂ] H.Space := { l with norm_map' := fun _ => rfl }
  let : CompleteSpace E := L.toIsometryEquiv.completeSpace
  let σ := H.transport (E := E) L.symm
  let j := H.transportEquiv (E := E) L.symm
  have hj := H.transportEquiv_intertwines L.symm
  have hσ := IsTopologicallyIrreducible.of_linearIsometryEquiv j hj hH
  have hσTemp := isTempered_of_isometricEmbedding j.symm.toLinearIsometry
    (H.transportEquiv_symm_intertwines L.symm) hHTemp
  let jL := (j.toContinuousLinearEquiv : H.Space →L[ℂ] σ.Space)
  let J := FrechetRepresentation.harishChandraSpaceEquivOfIntertwining R
    (π₁ := H.toFrechet) (π₂ := σ.toFrechet) j.toContinuousLinearEquiv hj
  refine ⟨σ, hσ, hσTemp, e.trans J, ?_, ?_⟩
  · intro k x
    exact (congrArg J (he.1 k x)).trans
      (harishChandraMapOfIntertwiner_k R (π := H.toFrechet) (σ := σ.toFrechet)
        jL hj k (e x))
  · intro Z x
    exact (congrArg J (he.2 Z x)).trans
      (harishChandraMapOfIntertwiner_lie R (π := H.toFrechet) (σ := σ.toFrechet)
        jL hj Z (e x))

end Langlands.RealReductive
