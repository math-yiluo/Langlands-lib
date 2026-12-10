import Langlands.Analysis.ConvergentPowerSeries.Noetherian
import Langlands.Analysis.ConvergentPowerSeries.Order
import Langlands.Analysis.ConvergentPowerSeries.Analytic
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Closed relations detected by finite Taylor coefficients -/

open MvPowerSeries Set
open scoped BigOperators

noncomputable section

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ ι X M : Type*} [Fintype σ] [Fintype ι] [TopologicalSpace X]

local notation "Series(" σ ")" => convergentSubalgebra σ

/-- The finite set of monomials of degree less than `k`. -/
private def jetIndices (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.range k).biUnion (degreeFinset σ)

private theorem mem_jetIndices {k : ℕ} {a : σ →₀ ℕ} :
    a ∈ jetIndices (σ := σ) k ↔ a.degree < k := by
  classical
  simp [jetIndices, Finset.mem_biUnion, mem_degreeFinset]

/-- Extract the coefficients of degree less than `k` from a finite tuple of series. -/
private def jet (k : ℕ) : (ι → Series(σ)) →ₗ[ℂ] (ι → jetIndices (σ := σ) k → ℂ) where
  toFun f i a := coeff a.1 (f i : MvPowerSeries σ ℂ)
  map_add' f g := by
    ext i a
    exact map_add (coeff a.1) _ _
  map_smul' c f := by
    ext i a
    exact map_smul (coeff a.1) c _

variable [AddCommGroup M] [Module Series(σ) M] [Module.Finite Series(σ) M]

private theorem eq_zero_iff_all_jets_mem_map
    (h : (ι → Series(σ)) →ₗ[Series(σ)] M) (f : ι → Series(σ)) :
    h f = 0 ↔ ∀ k, jet k f ∈ (h.ker.restrictScalars ℂ).map (jet k) := by
  classical
  let m := IsLocalRing.maximalIdeal Series(σ)
  constructor
  · intro hf k
    exact ⟨f, hf, rfl⟩
  · intro hf
    have hmem : h f ∈ (⨅ k : ℕ, m ^ k • ⊤ : Submodule Series(σ) M) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨g, hg, he⟩ := hf k
      change h g = 0 at hg
      have hfg (i : ι) : f i - g i ∈ m ^ k := by
        apply mem_maximalIdeal_pow_of_coeff_eq_zero
        intro a ha
        have hcoeff := congrFun (congrFun he i) ⟨a, mem_jetIndices.mpr ha⟩
        change coeff a (g i : MvPowerSeries σ ℂ) =
          coeff a (f i : MvPowerSeries σ ℂ) at hcoeff
        rw [AddSubgroupClass.coe_sub, map_sub, hcoeff, sub_self]
      have hs : f - g = ∑ i : ι, (f i - g i) • (Pi.single i (1 : Series(σ))) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sub_zero (h f), ← hg, ← map_sub, hs, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem_smul (hfg i) Submodule.mem_top
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m
      (IsLocalRing.maximalIdeal.isMaximal Series(σ)).ne_top,
      Submodule.mem_bot] at hmem
    exact hmem

/-- If each Taylor coefficient of a tuple depends continuously on a parameter, vanishing of
the tuple under a linear map to a finite module over the convergent series ring is closed. -/
theorem isClosed_linearRelation_of_continuous_coeff
    (h : (ι → Series(σ)) →ₗ[Series(σ)] M) (f : X → ι → Series(σ))
    (hf : ∀ i a, Continuous fun x => coeff a (f x i : MvPowerSeries σ ℂ)) :
    IsClosed {x | h (f x) = 0} := by
  classical
  have he : {x | h (f x) = 0} =
      ⋂ k : ℕ, (fun x => jet k (f x)) ⁻¹' ↑((h.ker.restrictScalars ℂ).map (jet k)) := by
    ext x
    rw [mem_ofPred_eq, mem_iInter, eq_zero_iff_all_jets_mem_map]
    rfl
  rw [he]
  apply isClosed_iInter
  intro k
  let D := ι → jetIndices (σ := σ) k → ℂ
  let S : Submodule ℂ D := (h.ker.restrictScalars ℂ).map (jet k)
  let : Module.Finite ℂ D := inferInstanceAs (Module.Finite ℂ (ι → jetIndices (σ := σ) k → ℂ))
  let : Module.Finite ℂ S := Module.Finite.of_injective S.subtype S.subtype_injective
  exact S.closed_of_finiteDimensional.preimage
    (continuous_pi fun i => continuous_pi fun a => hf i a.1)

end Langlands.Analysis.ConvergentPowerSeries
