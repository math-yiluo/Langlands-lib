import Langlands.Representation.RealReductive.CompactConjugationSmoothing
import Langlands.Representation.RealReductive.CompactBlockCompression
import Langlands.Analysis.HilbertSumTraceProof

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The regular character on a compact regular part of the exponential slice
is a uniform limit of absolutely convergent weighted sums of compact traces. -/
theorem compactCartanBlockTrace {R : RealReductiveGroup 𝔸 G} [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (π : HilbertRepresentation.{v,w} G)
    (hu : π.IsUnitary) {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    {θ : 𝔱 → ℂ} (hθ : ∀ (X : 𝔱) (g : R.zeroGroup), (g : G) = R.exp X → θ X = Θ g)
    (κ : Representation ℂ R.maximalCompact π.Space) (hκ : ∀ k x, κ k x = π.action (k : G) x)
    {I : Type w} (B : I → Submodule ℂ π.Space)
    (hB : ∀ i, IsIrreducibleSubrepresentation κ (B i)) [∀ i, FiniteDimensional ℂ (B i)]
    (ho : ∀ i j, i ≠ j → ∀ (x : B i) (y : B j), ⟪(x : π.Space), (y : π.Space)⟫_ℂ = 0)
    (hd : (⨆ i, B i).topologicalClosure = ⊤)
    (k : 𝔱 → R.maximalCompact) (hk : ∀ X, (k X : G) = R.exp X)
    {S : Set 𝔱} (hS : IsCompact S) (hr : ∀ X ∈ S, R.IsRegular (R.exp (X : R.lieAlgebra))) :
    let σ := fun i => (⟨B i, fun g _ hx => (hB i).2.2.1 g _ hx⟩ : Subrepresentation κ).toRepresentation
    ContinuousOn θ S ∧
    (∀ i X, ‖LinearMap.trace ℂ (B i) (σ i (k X))‖ ≤ (Module.finrank ℂ (B i) : ℝ)) ∧
    ∃ b : ℕ → I → ℂ, (∀ n i, ‖b n i‖ ≤ 1) ∧ (∀ i, Tendsto (fun n => b n i) atTop (𝓝 1)) ∧
      (∀ n, Summable (fun i => ‖b n i‖ * (Module.finrank ℂ (B i) : ℝ))) ∧
      TendstoUniformlyOn (fun n X => ∑' i, b n i * LinearMap.trace ℂ (B i) (σ i (k X))) θ atTop S := by
  intro σ
  obtain ⟨hcont, T, htc, hnorm, ht, hc, htc', hlim⟩ :=
    R.exists_compactCartanSmoothing μ π hu h𝔱 hΘ hθ hS hr
  let p := π.action.comp R.maximalCompact.subtype
  have hp (g : R.maximalCompact) (x y : π.Space) : ⟪p g x, p g y⟫_ℂ = ⟪x, y⟫_ℂ := hu g x y
  have hσ (i : I) (g : R.maximalCompact) (x : B i) : (σ i g x : π.Space) = p g x := hκ g x
  choose c hn hl hdim htr using fun i =>
    exists_blockTrace_scalars p hp κ hκ (B i) (hB i) (σ i) (hσ i) T hnorm ht hc
  have hsum : IsHilbertSum ℂ (fun i => B i) (fun i => (B i).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal _ ho hd.ge
  refine ⟨hcont, fun i X => norm_blockTrace_le p hp (B i) (σ i) (hσ i) (k X),
    fun n i => c i n, fun n i => hn i n, hl, fun n => ?_, ?_⟩
  · have hs := (hilbertSum_trace_hasSum B hsum _ (htc n)).1
    simpa only [hdim, norm_mul, Complex.norm_natCast] using hs
  · have he (n : ℕ) (X : 𝔱) : (∑' i, c i n * LinearMap.trace ℂ (B i) (σ i (k X))) =
        operatorTrace (π.action (R.exp X) ∘L T n) := by
      have heq : p (k X) = π.action (R.exp X) := congrArg π.action (hk X)
      have htX : IsTraceClass (p (k X) ∘L T n) := by rw [heq]; exact htc' n X
      rw [← heq]
      have h := (hilbertSum_trace_hasSum B hsum _ htX).2.tsum_eq
      simpa only [htr] using h
    simp_rw [he]
    exact hlim

end Langlands.RealReductive
