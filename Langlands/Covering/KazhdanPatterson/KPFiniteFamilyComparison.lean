import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance
import Langlands.Representation.Archimedean.RealInductionStagesFamily

/-! # Comparison of normalized values on finite-dimensional holomorphic families -/

noncomputable section

open Filter Set Topology Langlands.Analysis.Meromorphic Langlands.Archimedean.InductionStages
open scoped Manifold

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- Compare a varying vector with its specialization under a family of linear forms
whose values on fixed vectors continue meromorphically with normalized limits. -/
theorem eq_normalizedLimits_of_finiteFamily {X : Type*} {r : ℕ}
    {V : Submodule ℂ (X → ℂ)} [FiniteDimensional ℂ V]
    (v : (Fin r → ℂ) → V) (hv : ∀ x, Differentiable ℂ (fun z => (v z : X → ℂ) x))
    {U D : Set (Fin r → ℂ)} (hD : IsOpen D) (hne : D.Nonempty)
    (L : ∀ z ∈ D, V →ₗ[ℂ] ℂ) {a : (Fin r → ℂ) → ℂ} {z₀ : Fin r → ℂ}
    (hL : ∀ b : V, ∃ (F : (Fin r → ℂ) → ℂ) (c : ℂ),
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) F U ∧ (∀ z (hz : z ∈ D), F z = L z hz b) ∧
      Tendsto (fun z => a z * F z) (𝓝[U] z₀) (𝓝 c))
    {f g : (Fin r → ℂ) → ℂ} {s t : ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) f U)
    (hg : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) g U)
    (hfe : ∀ z (hz : z ∈ D), f z = L z hz (v z))
    (hge : ∀ z (hz : z ∈ D), g z = L z hz (v z₀))
    (hs : Tendsto (fun z => a z * f z) (𝓝[U] z₀) (𝓝 s))
    (ht : Tendsto (fun z => a z * g z) (𝓝[U] z₀) (𝓝 t)) : s = t := by
  classical
  let B := Module.finBasis ℂ V
  choose F c hF hFe hFc using fun i => hL (B i)
  have hd (i) : Differentiable ℂ (fun z => B.coord i (v z)) := by
    obtain ⟨m, p, d, he⟩ := exists_eval_sum V (B.coord i)
    simp only [he]
    exact Differentiable.fun_sum fun j _ => (hv (p j)).const_mul _
  have hsum (u : (Fin r → ℂ) → V)
      (hu : ∀ i, Differentiable ℂ (fun z => B.coord i (u z)))
      (φ : (Fin r → ℂ) → ℂ) (hφ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) φ U)
      (he : ∀ z (hz : z ∈ D), φ z = L z hz (u z)) :
      Tendsto (fun z => a z * φ z) (𝓝[U] z₀) (𝓝 (∑ i, B.coord i (u z₀) * c i)) := by
    let T (i) (z : Fin r → ℂ) := B.coord i (u z) * F i z
    have hm : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (∑ i, T i) U :=
      IsMeromorphicOn.sum Finset.univ hf.1 hf.2.1 fun i _ =>
        isMeromorphicOn_differentiable_mul (hu i) (hF i)
    have heq := hφ.eq_of_eqOn_isOpen hm hD hne (by
      intro z hz _ _
      rw [he z hz, Finset.sum_apply]
      conv_lhs => rw [← B.sum_repr (u z), map_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold T
      rw [map_smul, smul_eq_mul, hFe i z hz]
      rfl)
    refine (tendsto_finsetSum Finset.univ (fun i _ =>
      (hu i).continuous.continuousWithinAt.tendsto.mul (hFc i))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heq z hz hz, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have : NeBot (𝓝[U] z₀) := mem_closure_iff_nhdsWithin_neBot.mp (hf.2.1 z₀)
  exact (tendsto_nhds_unique hs (hsum v hd f hf hfe)).trans
    (tendsto_nhds_unique (hsum (fun _ => v z₀) (fun _ => differentiable_const _) g hg hge) ht)

end Langlands.KazhdanPatterson
