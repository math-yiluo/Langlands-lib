import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Functions with the traces of a central measure on `K`

Let `G = 𝐆(ℝ)` be a topologically connected group of real points of a connected reductive
group `𝐆` over `ℝ`, with `⁰G = G`. Let `φ` be a continuous, `K`-finite class function on `K`
such that the measure `φ dk` has trace `0` on every irreducible admissible representation
on which the Casimir element acts by a scalar other than one value `c`. Then `φ dk` has the
traces of a smooth, compactly supported, bi-`K`-finite function with support in any given
neighbourhood of `K`. Such a function is the regularization of `φ dk` by a multiplier that
depends only on the Casimir value and equals `1` at `c` (Labesse 1991, Proposition 4, with
Arthur's multipliers).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Functions with the traces of a central measure on `K`.** Let `G = 𝐆(ℝ)` be the real
points of a connected reductive group `𝐆` over `ℝ` (`R.IsConnectedRealPoints`), connected as
a topological space, with `⁰G = G`. Let `Ω = R.casimir Y s` be the Casimir element of the
trace form, built from a basis `Y` of `𝔤` that is orthonormal for `R.lieTraceForm` and
adapted to `𝔤 = 𝔨₀ ⊕ 𝔭` (`Y a ∈ 𝔭` with `s a = 1`, or `Y a ∈ 𝔨₀` with `s a = -1`). Let
`φ : G → ℂ` be continuous on `K`, invariant under conjugation by `K` on `K`, and `K`-finite
on `K`, and let `c ∈ ℂ`. Assume that for every admissible Hilbert representation `π` whose
Harish-Chandra module `(ρ, dπ)` is irreducible and on which `dπ(Ω)` acts as a scalar
`c' ≠ c`, the operator `∫_K φ(k) π(k) dk` (`dk` of total mass one) is trace class with
trace `0`. Then for every Haar measure `μ` on `⁰G = G` and every neighbourhood `W` of `K`
there is a smooth, compactly supported, bi-`K`-finite `f : G → ℂ` with support in `W` such
that, for every admissible Hilbert representation `π` whose Harish-Chandra module has
finite length, `∫_K φ(k) π(k) dk` and `∫_G f(g) π(g) dμ(g)` are trace class with the same
trace. -/
def RegularizedMeasureExistenceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → ConnectedSpace G → R.zeroGroup = ⊤ →
  ∀ (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ),
    (∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) →
    (∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra)) →
  ∀ φ : G → ℂ, Continuous (fun k : R.maximalCompact => φ k) →
    (∀ k x : R.maximalCompact, φ ((k : G) * x * (k : G)⁻¹) = φ x) →
    (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => φ ((k : G) * x))).FG →
  ∀ c : ℂ,
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIrreducible →
        ∀ c' : ℂ, (∀ x, UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = c' • x) →
          c' ≠ c → HasTraceOn V.action R.maximalCompact R.maximalCompactHaar φ 0) →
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
    ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
        ∃ c : ℂ, HasTraceOn V.action R.maximalCompact R.maximalCompactHaar φ c ∧
          HasTraceOn V.action R.zeroGroup μ f c

end Langlands.RealReductive
