import Langlands.Covering.KazhdanPatterson.KPLeviPowerRestriction
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine

/-! # Compression bounds from a genuine model in local coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.UnitaryOccurrence _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
open private exists_cover_occurrence from Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
attribute [local instance] trivialCoefficientAction

variable {M H E : Type} [Group M] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Compression bounds on the open subgroup `N`. The second bound is
needed only under the extra place condition `P` and with full level invariants. -/
def HasRestrictedCompressions (π : H →* (E →L[ℂ] E)) (N L : Subgroup H) (P : Prop) : Prop :=
  HasSmallCompressions (π.comp N.subtype) ∧
    (P → fixedSpace π L ≠ ⊥ → HasScalarCompression (π.comp N.subtype) (L.comap N.subtype))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s+1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {ρ : Representation ℂ M E} (hu : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ)
  (j : H →* M) (hj : IsCentralizerFactor j) (hc : ∀ x, Continuous fun h => ρ (j h) x)

include hn hi hj hc in
/-- Use an admissible irreducible occurrence in split coordinates. The
character of the ambient action descends to the model by injectivity. -/
theorem HasRestrictedCompressions.of_split [Nontrivial E]
    (e : letI := D.topology; H ≃ₜ* σ.Extension)
    (N : OpenSubgroup H) (hN : IsCentralizerFactor N.toSubgroup.subtype)
    (L : Subgroup H) (hl : HasLevelCorrection N.toSubgroup.subtype L)
    (P : Prop) (hL : P → IsOpen (L : Set H) ∧ IsCompact (L : Set H))
    (ε : rootsOfUnity n F →* ℂˣ)
    (hg : letI := D.topology; ∀ a x, ρ (j (e.symm (inl σ a))) x = (ε a : ℂ) • x)
    (hb : letI := D.topology
          P → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V),
            τ.IsIrreducible → IsAdmissible τ → (∀ a x, τ (inl σ a) x = (ε a : ℂ) • x) →
            Module.finrank ℂ (fixedVectors τ (L.map e.toMonoidHom)) ≤ 1) :
    HasRestrictedCompressions ((boundedAction ρ hu).comp j) N.toSubgroup L P := by
  let := D.topology
  let f := j.comp e.symm.toMonoidHom
  have hf (h : H) : f (e h) = j h := congrArg j (e.symm_apply_apply h)
  have hd (m : M) : ∃ z, (∀ y, f y * z = z * f y) ∧ ∃ y, m = z * f y := by
    obtain ⟨z,hz,b,rfl⟩ := hj m
    exact ⟨z,fun y => (hz (e.symm y)).symm.eq,e b,by rw [hf]⟩
  obtain ⟨V,_,_,τ,ha,ht,T,hT,hT'⟩ := exists_cover_occurrence σ D hn (boundedAction ρ hu) f hd
    (fun m => inner_map_map_of_norm hu m) (fun x => (hc x).comp e.symm.continuous) hi
  have hmodel : HasModelMap (τ.comp e.toMonoidHom) ((boundedAction ρ hu).comp j) := by
    refine ⟨T,hT,fun h x => ?_⟩
    exact (hT' (e h) x).trans (congrArg (fun m => boundedAction ρ hu m (T x)) (hf h))
  have had := isAdmissible_comp_continuousMulEquiv τ e ha
  have hcl : IsClosedEmbedding N.toSubgroup.subtype := N.isClosed.isClosedEmbedding_subtypeVal
  have hop : IsOpenMap N.toSubgroup.subtype := N.isOpen.isOpenMap_subtype_val
  constructor
  · apply HasModelMap.small_restrict hu hi hj hmodel had hN hcl hop
    intro U hU
    have hV := e.isOpenMap.image_mem_nhds hU
    change e '' U ∈ 𝓝 (e 1) at hV
    rw [map_one] at hV
    obtain ⟨a,_,hs⟩ := exists_isKPGoodLevel_subset σ D hn hV
    refine ⟨(kpLevelOpenSubgroup σ D a).comap e.toMonoidHom e.continuous,
      e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_kpLevelSubgroup σ D a),?_⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hs (show e x ∈ kpLevelOpenSubgroup σ D a from hx)
    exact e.injective hyx ▸ hy
  · intro hP hfix
    obtain ⟨ho,hk⟩ := hL hP
    refine HasModelMap.scalar_restrict hu hi hj hmodel had hN hcl hop ⟨L,ho⟩ hk hl hfix ?_
    have ht' : Function.Injective T := by
      let S : τ.IntertwiningMap (ρ.comp f) := ⟨T,fun g => LinearMap.ext (hT' g)⟩
      exact (Representation.IsIrreducible.injective_or_eq_zero S).resolve_right
        fun h => hT (congrArg Representation.IntertwiningMap.toLinearMap h)
    have hg' (a) (x : V) : τ (inl σ a) x = (ε a : ℂ) • x := by
      apply ht'
      rw [hT',map_smul]
      exact hg a (T x)
    change Module.finrank ℂ (fixedVectors (τ.comp e.toMonoidHom) L) ≤ 1
    rw [fixedVectors_comp_mulEquiv τ e.toMulEquiv L,← Subgroup.map_equiv_eq_comap_symm' e.toMulEquiv L]
    exact hb hP V τ ht ha hg'

end Langlands.KazhdanPatterson
