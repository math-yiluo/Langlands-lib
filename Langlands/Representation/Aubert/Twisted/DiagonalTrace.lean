import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Diagonal traces for summands and ambient spaces in independent universes -/

noncomputable section

namespace Langlands

universe uV uι uW

namespace FiniteRankEnd

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A resolution of the identity gives the finite-rank trace as a sum of traces
on the corresponding source spaces. -/
theorem trace_eq_sum_of_resolution' {ι : Type uι} [Fintype ι]
    {W : ι → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (j : ∀ i, W i →ₗ[ℂ] V) (q : ∀ i, V →ₗ[ℂ] W i)
    (hsum : ∑ i, j i ∘ₗ q i = LinearMap.id) (T : finiteRankEnd V) :
    trace T = ∑ i, trace (⟨(q i ∘ₗ T.val) ∘ₗ j i,
      (T.property.comp_left (q i)).comp_right (j i)⟩ : finiteRankEnd (W i)) := by
  let S (i : ι) : finiteRankEnd V :=
    ⟨j i ∘ₗ (q i ∘ₗ T.val), (T.property.comp_left (q i)).comp_left (j i)⟩
  have hT : T = ∑ i, S i := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    ext v
    change T.val v = (∑ i, (S i).val) v
    rw [LinearMap.sum_apply]
    exact (LinearMap.congr_fun hsum (T.val v)).symm.trans (LinearMap.sum_apply _ _ _)
  calc
    trace T = ∑ i, trace (S i) := by rw [hT, map_sum]
    _ = _ := Finset.sum_congr rfl fun i _ =>
      trace_comp_of_hasNoetherianRange (q i ∘ₗ T.val) (T.property.comp_left (q i)) (j i)

end FiniteRankEnd

namespace Aubert.Twisted

open BaseChange MeasureTheory HarmonicAnalysis

universe uG

section Diagonal

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Resolve a distribution into diagonal traces using equivariant inclusions and projections.
The endomorphism whose trace is taken can mix the summands. -/
theorem twistedDistribution_eq_sum_diagonal {ι : Type uι} [Fintype ι]
    {W : ι → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (π : ∀ i, Representation ℂ G (W i)) (hπ : ∀ i, IsAdmissible (π i))
    (j : ∀ i, (π i).IntertwiningMap ρ) (q : ∀ i, ρ.IntertwiningMap (π i))
    (hsum : ∑ i, (j i).toLinearMap ∘ₗ (q i).toLinearMap = LinearMap.id)
    (T : Module.End ℂ V) :
    twistedDistribution μ ρ hρ T =
      ∑ i, twistedDistribution μ (π i) (hπ i)
        ((q i).toLinearMap ∘ₗ T ∘ₗ (j i).toLinearMap) := by
  ext f
  rw [LinearMap.sum_apply]
  simp_rw [twistedDistribution_apply]
  rw [FiniteRankEnd.trace_eq_sum_of_resolution' (fun i => (j i).toLinearMap)
    (fun i => (q i).toLinearMap) hsum]
  refine Finset.sum_congr rfl fun i _ => congrArg FiniteRankEnd.trace (Subtype.ext ?_)
  ext v
  exact Hecke.integratedAction_intertwiner μ hρ.1 (hπ i).1 (q i) f (T (j i v))

end Diagonal

end Aubert.Twisted

end Langlands
