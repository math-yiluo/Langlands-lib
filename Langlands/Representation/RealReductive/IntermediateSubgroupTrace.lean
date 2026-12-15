import Langlands.Representation.RealReductive.FiniteIndexInducedTrace
import Langlands.Representation.RealReductive.SubgroupIntegratedTrace

/-! # Finite-index character sums on a smaller normal subgroup -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory MeasureTheory.Measure
set_option autoImplicit false

namespace Langlands.RealReductive

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Sum over cosets of the inducing subgroup `U` of a character on a normal subgroup `H`,
translated by inverse representatives. -/
def intermediateSubgroupCharacterSum (H U : Subgroup G) [H.Normal]
    (r : G ⧸ U → G) (Θ : H → ℂ) (h : H) : ℂ :=
  ∑ᶠ q, Θ ((normalSubgroupConjugation H (r q)).symm h)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (H U : Subgroup G) [H.Normal] [U.Normal] [Fintype (G ⧸ U)]
  (π : U →* (E →L[ℂ] E))

local notation "P" => PiLp 2 (fun _ : G ⧸ U => E)
local notation "ρ" => finiteIndexInducedAction U π

/-- On tests supported in `H ≤ U`, the trace of induction from `U` is the pairing
with the sum over `G/U` of the translated trace densities for the restriction to `H`. -/
theorem integral_intermediateSubgroupCharacterSum
    (hle : H ≤ U) (hH : MeasurableSet (H : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (σ : H →* (E →L[ℂ] E)) (hσ : ∀ h : H, π (Subgroup.inclusion hle h) = σ h)
    (Θ : H → ℂ) (r : G ⧸ U → G) (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (f : G → ℂ) (hf : ∀ g ∉ H, f g = 0) (T : P →L[ℂ] P) (htc : IsTraceClass T)
    (hT : ∀ v : P, Integrable (fun g : G => f g • ρ g v) μ ∧
      T v = ∫ g : G, f g • ρ g v ∂μ)
    (htrace : ∀ q, Integrable (fun h : H => f (r q * (h : G) * (r q)⁻¹) * Θ h)
        (μ.comap Subtype.val) ∧
      ∃ B : E →L[ℂ] E,
        operatorTrace B = (∫ h : H, f (r q * (h : G) * (r q)⁻¹) * Θ h
          ∂(μ.comap Subtype.val)) ∧
        ∀ x : E, B x = ∫ h : H, f (r q * (h : G) * (r q)⁻¹) • σ h x
          ∂(μ.comap Subtype.val)) :
    Integrable (fun h : H => f h * intermediateSubgroupCharacterSum H U r Θ h)
      (μ.comap Subtype.val) ∧
    (∫ h : H, f h * intermediateSubgroupCharacterSum H U r Θ h ∂(μ.comap Subtype.val)) =
      operatorTrace T := by
  classical
  let i := finiteIndexInducedIdentityInclusion U π
  let p := (finiteIndexInducedIdentityEvaluation U π).val
  have hi (h : H) (x : E) : ρ (h : G) (i x) = i (σ h x) := by
    rw [← hσ]
    exact finiteIndexInducedIdentityInclusion_intertwines U π (Subgroup.inclusion hle h) x
  have hpi := finiteIndexInducedIdentityEvaluation_inclusion U π
  let ν : Measure H := μ.comap Subtype.val
  let a (q : G ⧸ U) := normalSubgroupConjugation H (r q)
  let F (q : G ⧸ U) (h : H) := f h * Θ ((a q).symm h)
  have hpres (q : G ⧸ U) : MeasurePreserving (a q) ν ν :=
    measurePreserving_normalSubgroupConjugation H hH μ (r q)
  have hme (q : G ⧸ U) : MeasurableEmbedding (a q) :=
    (a q).isOpenEmbedding.measurableEmbedding
  have hcomp (q : G ⧸ U) (h : H) :
      F q (a q h) = f (r q * (h : G) * (r q)⁻¹) * Θ h := by
    simp only [F, Homeomorph.symm_apply_apply, a, normalSubgroupConjugation_coe]
  have hInt (q : G ⧸ U) : Integrable (F q) ν :=
    ((hpres q).integrable_comp_emb (hme q)).mp
      ((htrace q).1.congr (ae_of_all _ fun h => (hcomp q h).symm))
  have hEq (q : G ⧸ U) :
      (∫ h : H, F q h ∂ν) = operatorTrace (conjugateCompressionAlong ρ i p T (r q)) := by
    obtain ⟨B, htr, hB⟩ := (htrace q).2
    have hcompU : conjugateCompressionAlong ρ i p T (r q) = B := by
      apply ContinuousLinearMap.ext
      intro x
      exact (conjugateCompressionAlong_integral ρ i p H hH μ σ hpi hi f hf T hT (r q) x).2.trans
        (hB x).symm
    rw [hcompU, htr, ← (hpres q).integral_comp (hme q) (F q)]
    exact integral_congr_ae (ae_of_all _ (hcomp q))
  rw [← conjugateCompressionTraceSum_finiteIndexInducedAction U π r hr T htc]
  simp only [intermediateSubgroupCharacterSum, conjugateCompressionTraceSum,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun q _ => hInt q), ?_⟩
  rw [integral_finsetSum Finset.univ (fun q _ => hInt q)]
  exact Finset.sum_congr rfl fun q _ => hEq q

end Langlands.RealReductive
