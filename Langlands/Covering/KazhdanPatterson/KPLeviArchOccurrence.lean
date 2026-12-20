import Langlands.Covering.KazhdanPatterson.KPLeviSeparateParameter
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Finite cyclic coefficients on the archimedean factor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis TraceFormula.IsotypicTrace Submodule
open scoped _root_.InnerProductSpace

variable {H M E : Type} [Group H] [Group M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Existence of a closed irreducible summand, with no multiplicity condition. -/
def HasIrreducibleOccurrence (ρ : Representation ℂ H E) : Prop :=
  ∃ W : Submodule ℂ E, IsIrreducibleSubrepresentation ρ W

variable [CompleteSpace E]

/-- Compression of a bounded intertwiner to a closed irreducible subspace is
scalar, so a single coefficient spans the family for each vector there. -/
theorem HasFiniteCyclicCoefficients.of_irreducible {ρ : Representation ℂ H E}
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) {W : Submodule ℂ E}
    (hi : IsIrreducibleSubrepresentation ρ W) {v : E} (hv : v ∈ W) :
    HasFiniteCyclicCoefficients ρ v := by
  have := hi.1.completeSpace_coe
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hi.2.1
  let π := boundedAction ρ hn
  let σ := restrictAction π W hi.2.2.1
  refine ⟨Submodule.span ℂ {fun g => ⟪ρ g v,v⟫_ℂ},inferInstance,fun A hA => ?_⟩
  let B := W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL
  have hB (g : H) : Commute B (σ g) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change W.starProjection (A (ρ g x)) = ρ g (W.starProjection (A x))
    rw [hA, starProjection_map_comm ρ hn hi.2.2.1]
  obtain ⟨a,ha⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute σ
    (restrictAction_inner π W hi.2.2.1 (fun g => inner_map_map_of_norm hn g))
    ⟨inferInstance,restrictAction_irreducible π W hi.2.2.1 hi.2.2.2⟩ B hB
  refine Submodule.mem_span_singleton.mpr ⟨a,?_⟩
  funext g
  let x : W := ⟨v,hv⟩
  change a * ⟪σ g x,x⟫_ℂ = ⟪(σ g x : E), A v⟫_ℂ
  rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
  change _ = ⟪σ g x,B x⟫_ℂ
  rw [ha, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]

theorem HasIrreducibleOccurrence.exists_finite {ρ : Representation ℂ H E}
    (h : HasIrreducibleOccurrence ρ) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients ρ v := by
  obtain ⟨W,hW⟩ := h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.2.1
  exact ⟨v,hne,.of_irreducible hn hW hv⟩

open _root_.CategoryTheory _root_.AlgebraicGeometry Global GroupScheme
open scoped _root_.CategoryTheory.MonObj

/-- Apply archimedean occurrence to an action presented by linear maps. -/
theorem IsCentralizerFactor.infinite_occurrence [Nontrivial E] (F : Type) [Field F]
    [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {ρ : Representation ℂ M E} (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
    (j : InfiniteAdelicGroupPoints F G →* M) (hj : IsCentralizerFactor j)
    (hc : ∀ x, Continuous fun g => ρ (j g) x) : HasIrreducibleOccurrence (ρ.comp j) := by
  obtain ⟨W,hW⟩ := Langlands.infiniteFactorOccurrence F G hG M E (boundedAction ρ hn) j
    (fun m => inner_map_map_of_norm hn m) hc (by
      intro m
      obtain ⟨c,hc,g,rfl⟩ := hj m
      exact ⟨g,c,(hc g).eq,fun g' => (hc g').symm.eq⟩) hi
  exact ⟨W,hW.2.1,hW.1,hW.2.2⟩

end Langlands.KazhdanPatterson
