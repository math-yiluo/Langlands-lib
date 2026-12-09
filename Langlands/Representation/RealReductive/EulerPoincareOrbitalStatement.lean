import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Euler–Poincaré functions with their orbital integrals

For a topologically connected group `G = 𝐆(ℝ)` of real points of a connected reductive group
`𝐆` over `ℝ`, with `⁰G = G` (for instance `U(p, q)`), a finite-dimensional representation `F`,
a Haar measure `μ` and a neighbourhood `W` of `K`,
there is a smooth bi-`K`-finite function
`f` supported in `W` whose traces are the Euler–Poincaré numbers `ep(𝔤, K; π ⊗ F)` of the
admissible representations of finite length, whose orbital integrals vanish at the regular
elements that are not elliptic, and whose orbital integral at an elliptic regular `γ` is
`tr F(γ)` for the centralizer measure of mass one (Labesse 1991, Propositions 5 and 12;
Clozel–Labesse 2011, Lemma 3.2 and Proposition 3.3, with `θ = 1`; Clozel–Labesse 1999,
Théorème A.1.1, is the earlier form for trivial coefficients).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Euler–Poincaré functions and their orbital integrals.** Let `G = 𝐆(ℝ)` be the
real points of a connected reductive group `𝐆` over `ℝ` (`R.IsConnectedRealPoints`), connected
as a topological space, with `⁰G = G`. (The first hypothesis makes the centralizer of a regular
element a finite extension of a torus; the second makes `K` connected, so that a regular
element of `K` has compact centralizer as soon as the measure `μ_F` is not zero.) Let `F` be a finite-dimensional continuous representation of `G`
with Harish-Chandra module `(ρF, dF)`, `μ` a Haar measure on `G = ⁰G` and `W` a
neighbourhood of `K`. There is a smooth, compactly supported, bi-`K`-finite `f : G → ℂ` with
support in `W` such that
(i) for every admissible Hilbert representation `π` whose Harish-Chandra module `(ρ, dπ)` has
finite length, `π(f) = ∫ f(g) π(g) dμ(g)` is trace class with trace
`ep(𝔤, K; π ⊗ F) = ∑_q (-1)^q dim H^q(𝔤, K; π ⊗ F)`;
(ii) at every regular `γ` that is not elliptic regular, the orbital integral of `f` is `0`,
for all orbital measure data;
(iii) at every elliptic regular `γ`, `m · O_γ(f) = tr F(γ)` for all orbital measure data whose
centralizer measure has total mass `m`. -/
def EulerPoincareOrbitalStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → ConnectedSpace G → R.zeroGroup = ⊤ →
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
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
        HasTraceOn V.action R.zeroGroup μ f (R.eulerPoincare ρ dπ ρF dF)) ∧
    (∀ γ : R.zeroGroup, R.IsRegular (γ : G) → ¬ R.IsEllipticRegular (γ : G) →
      ∀ m : OrbitalMeasureData μ γ, orbitalIntegralOn m (fun x : R.zeroGroup => f x) = 0) ∧
    (∀ γ : R.zeroGroup, R.IsEllipticRegular (γ : G) →
      ∀ m : OrbitalMeasureData μ γ,
        (m.centralizer Set.univ).toReal * orbitalIntegralOn m (fun x : R.zeroGroup => f x) =
          LinearMap.trace ℂ F.Space (F.action (γ : G)).toLinearMap)

end Langlands.RealReductive
