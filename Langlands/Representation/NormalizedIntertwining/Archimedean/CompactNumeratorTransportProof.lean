import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactNumeratorTransport

/-! # Meromorphic numerators on fixed spaces of sections -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Archimedean.RealBlockMultiplierAnalytic

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {ι : Type} [Fintype ι]
  {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

theorem MeromorphicFamily.compactRestriction_transportedNumerator
    (P : MeromorphicFamily π π' θ θ') (s : Fin B.length → ℂ) (s' : Fin B'.length → ℂ)
    (t : ι → ℂ) (f : inducedKFinite π s) :
    compactRestriction (P.transportedNumerator s s' t f) =
      P.chartNumerator t (compactRestriction f) := by
  simp only [MeromorphicFamily.transportedNumerator, LinearMap.comp_apply,
    compactRestriction_changeExponents, P.chart]

/-- An interpolation formula on the compact chart gives finite-dimensionality
and weak analyticity after transport to the fixed space. -/
theorem compactNumeratorTransport :
    CompactNumeratorTransportStatement (π := π) (π' := π') (θ := θ) (θ' := θ') := by
  classical
  intro P s s' f hadm
  obtain ⟨L, hL⟩ := (compactRestriction (π := π') (s := s')).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective s'))
  obtain ⟨κ, _, k, m, E, _, hE⟩ := P.exists_chartNumerator_expansion hadm f
  have hexp (t : ι → ℂ) : P.transportedNumerator s s' t f =
      ∑ j : κ, P.chartNumerator t (compactRestriction f) (k j) (m j) • L (E j) := by
    have h := LinearMap.congr_fun hL (P.transportedNumerator s s' t f)
    change L (compactRestriction (P.transportedNumerator s s' t f)) =
      P.transportedNumerator s s' t f at h
    rw [← h, P.compactRestriction_transportedNumerator]
    nth_rw 1 [hE t]
    simp only [map_sum, map_smul]
  constructor
  · refine ⟨Submodule.span ℂ (Set.range fun j => L (E j)), FiniteDimensional.span_of_finite _
      (Set.finite_range _), fun t => ?_⟩
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro u hu z₀ ℓ
    have he : (fun z => ℓ (P.transportedNumerator s s' (u z) f)) =
        fun z => ∑ j : κ, P.chartNumerator (u z) (compactRestriction f) (k j) (m j) *
          ℓ (L (E j)) := by
      funext z
      rw [hexp (u z), map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [he]
    apply Differentiable.analyticAt
    exact Differentiable.fun_sum fun j _ =>
      ((P.chartNumerator_differentiable (compactRestriction f) (k j) (m j)).comp hu).mul
        (differentiable_const _)

end Langlands.NormalizedIntertwining.Archimedean
