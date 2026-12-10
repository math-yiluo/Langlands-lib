import Langlands.Representation.Archimedean.DolbeaultComplex
import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Existence of index functions

For a topologically connected group `G = 𝐆(ℝ)` of real points of a connected reductive group
`𝐆` over `ℝ`, with `⁰G = G` and a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of its
Harish-Chandra pair, a finite-dimensional representation `E` of `K`, a Haar measure `μ` and a
neighbourhood `W` of `K`, there is a smooth bi-`K`-finite function `f` supported in `W` whose
traces on the admissible representations of finite length are the Dolbeault indices
`I(V; E)` (Labesse 1991, Propositions 4 and 5, in Dolbeault form). This is clause (i) of
`IndexFunctionStatement` alone.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Existence of index functions.** Let `G = 𝐆(ℝ)` be the real points of a connected
reductive group `𝐆` over `ℝ` (`R.IsConnectedRealPoints`), connected as a topological space,
with `⁰G = G`. Let `Hg` be a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of the pair
`R.harishChandraPair`, `E` a finite-dimensional representation `σ_K` of `K` whose matrix
coefficients are continuous, with differential `σ : 𝔨_ℂ → End E`
(`R.IsKTypeDifferential σK σ`), `μ` a Haar measure on `G = ⁰G` and `W` a neighbourhood of
`K`. There is a smooth, compactly supported, bi-`K`-finite `f : G → ℂ` with support in `W`
such that for every admissible Hilbert representation `π` whose Harish-Chandra module
`(ρ, dπ)` has finite length, `π(f) = ∫ f(g) π(g) dμ(g)` is trace class with trace the
Dolbeault index `I(V; E) = ∑_q (−1)^q dim Hom_K(Λ^q 𝔭⁻ ⊗ E, V)`
(`Hg.dolbeaultIndex ρ dπ σK σ`). -/
def IndexFunctionExistenceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → ConnectedSpace G → R.zeroGroup = ⊤ →
  ∀ (Hg : HermitianGrading R.harishChandraPair) (E : Type w₂) [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σK : Representation ℂ R.maximalCompact E)
    (σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
    R.IsKTypeDifferential σK σ →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ W ∈ nhdsSet (R.maximalCompact : Set G),
  ∃ f : G → ℂ,
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧
    HasCompactSupport f ∧ tsupport f ⊆ W ∧
    (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => f ((p.1 : G) * g * (p.2 : G)))).FG ∧
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
        HasTraceOn V.action R.zeroGroup μ f (Hg.dolbeaultIndex ρ dπ σK σ : ℂ))

end Langlands.RealReductive
