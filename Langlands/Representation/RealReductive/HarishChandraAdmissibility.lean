import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.KFiniteDual

/-! # Admissibility from the Harish-Chandra module -/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors Matrix MeasureTheory

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

local notation "K" => R.maximalCompact
local notation "S" => harishChandraSpace R π

/-- The subspace spanned by the values of intertwiners from a given compact matrix action
into the Harish-Chandra space, viewed inside the Fréchet space. -/
def harishChandraIntertwinerEvalSpace (ρ : Representation ℂ K S) {d : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) : Submodule ℂ π.Space :=
  (LinearMap.range (KFiniteDual.evalSum (gkIntertwiners ρ d τ))).map (S).subtype

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option backward.isDefEq.respectTransparency false in
/-- Admissibility of the smooth `K`-finite module implies admissibility of its Fréchet
representation. Each compact matrix type on the Fréchet space is recovered by averaging
the dense Harish-Chandra space and taking the closure of a finite-dimensional subspace. -/
theorem isAdmissibleLC_of_admissible_harishChandra
    {ρ : Representation ℂ K S} (hρ : ∀ (k : K) (x : S), (ρ k x : π.Space) = π.action (k : G) x)
    (hadm : IsAdmissibleGKModule ρ) : IsAdmissibleLC π.action K := by
  have := t2Space_group R
  intro d τ hτ
  let E := harishChandraIntertwinerEvalSpace R π ρ τ
  have : FiniteDimensional ℂ (gkIntertwiners ρ d τ) := hadm d τ hτ
  have : FiniteDimensional ℂ E := by
    change FiniteDimensional ℂ ((LinearMap.range (KFiniteDual.evalSum
      (gkIntertwiners ρ d τ))).map (S).subtype)
    infer_instance
  let σ := π.action.comp (K).subtype
  let μ := R.maximalCompactHaar
  have hσ := continuous_action_maximalCompact R π
  have havg (i : Fin d) (w : S) (y : Fin d → ℂ) :
      compactAverage μ σ (matrixCoeffWeight τ hτ i y) (w : π.Space) ∈ E := by
    let ρ' := π.linearRepresentation.comp (K).subtype
    let W := orbitSubrepresentation ρ' (w : π.Space)
    have : FiniteDimensional ℂ W.toSubmodule := w.2.1
    have hW : W.toSubmodule ≤ S := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      change π.action (k : G) w ∈ S
      rw [← hρ k w]
      exact (ρ k w).2)
    let A := averageIntertwiner μ hσ τ hτ i (w : π.Space)
    let B : (Fin d → ℂ) →ₗ[ℂ] S := A.val.codRestrict S fun x =>
      hW (compactAverage_mem hσ W.toSubmodule (Submodule.closed_of_finiteDimensional _)
        W.apply_mem_toSubmodule (matrixCoeffWeight τ hτ i x) (self_mem_orbitSpan ρ' w))
    have hB : B ∈ gkIntertwiners ρ d τ := by
      intro k x
      apply Subtype.ext
      exact (A.2 k x).trans (hρ k (B x)).symm
    exact ⟨B y, KFiniteDual.apply_mem_range_evalSum _ hB y, rfl⟩
  have havgAll (i : Fin d) (w : π.Space) (y : Fin d → ℂ) :
      compactAverage μ σ (matrixCoeffWeight τ hτ i y) w ∈ E := by
    let A := compactAverageCLM μ hσ (matrixCoeffWeight τ hτ i y)
    have hw : w ∈ closure (S : Set π.Space) := by
      rw [← Submodule.topologicalClosure_coe, topologicalClosure_harishChandraSpace R π]
      trivial
    exact closure_minimal (Set.Subset.rfl) (Submodule.closed_of_finiteDimensional E)
      (map_mem_closure A.continuous hw fun _ h => havg i ⟨_, h⟩ y)
  have hmaps (T : (Fin d → ℂ) →ₗ[ℂ] π.Space) (hT : ∀ (k : K) (y : Fin d → ℂ),
      T (τ k *ᵥ y) = σ k (T y)) (y : Fin d → ℂ) : T y ∈ E := by
    let b := Pi.basisFun ℂ (Fin d)
    have hsum : ∀ k : K, ∑ i, (τ k⁻¹ *ᵥ y) i • σ k (T (b i)) = T y := by
      intro k
      calc
        _ = σ k (T (∑ i, (τ k⁻¹ *ᵥ y) i • b i)) := by
          simp only [map_sum, map_smul]
        _ = σ k (T (τ k⁻¹ *ᵥ y)) := by
          rw [show (∑ i, (τ k⁻¹ *ᵥ y) i • b i) = τ k⁻¹ *ᵥ y from
            b.sum_repr (τ k⁻¹ *ᵥ y)]
        _ = T y := by
          rw [hT, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
          rfl
    have hint := HasWeakIntegral.finset_sum (μ := μ) Finset.univ fun i _ =>
      hasWeakIntegral_compactAverage hσ (matrixCoeffWeight τ hτ i y) (T (b i))
    have hval := (hasWeakIntegral_const (μ := μ) (T y)).unique
      (hint.congr_ae (Filter.Eventually.of_forall fun k => hsum k))
    rw [hval]
    exact E.sum_mem fun i _ => havgAll i (T (b i)) y
  let L : ((Fin d → ℂ) →ₗ[ℂ] E) →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] π.Space) :=
    LinearMap.llcomp ℂ _ E π.Space E.subtype
  change FiniteDimensional ℂ (intertwinersOf σ d τ)
  refine Submodule.finiteDimensional_of_le (S₂ := L.range) ?_
  intro T hT
  exact ⟨T.codRestrict E (hmaps T hT), rfl⟩

end Langlands.RealReductive
