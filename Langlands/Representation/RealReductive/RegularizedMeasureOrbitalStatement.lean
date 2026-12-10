import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Orbital integrals of functions with the traces of a central measure on `K`

For a topologically connected group `G = 𝐆(ℝ)` of real points of a connected reductive group
`𝐆` over `ℝ`, with `⁰G = G` and a compact Cartan subgroup, let `φ` be a continuous,
`K`-finite class function on `K`. Every smooth, compactly supported, bi-`K`-finite `f` on
`G` whose traces on the admissible representations of finite length are those of the
measure `φ dk` on `K` (`dk` of total mass one) has orbital integral `0` at the regular elements that are not
elliptic, and at an elliptic regular `k ∈ K` its orbital integral `O_k(f)` satisfies
`m · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)` for the centralizer measure of total mass `m`
(Clozel–Labesse 2011, Theorem 2.2, with the argument of Lemma 3.2 and Proposition 3.3, for
`θ = 1`). The Euler–Poincaré functions are the case `φ = tr F · det(1 − Ad | 𝔭)`.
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

/-- **Orbital integrals of functions with the traces of a central measure on `K`.** Let
`G = 𝐆(ℝ)` be the real points of a connected reductive group `𝐆` over `ℝ`
(`R.IsConnectedRealPoints`), connected as a topological space, with `⁰G = G` and with an
elliptic regular element (equivalently, a compact Cartan subgroup). Let `φ : G → ℂ` be
continuous on `K`, invariant under conjugation by `K` on `K`, and `K`-finite on `K`; let
`dk` be the Haar measure of `K` of total mass one, `μ` a Haar measure on `⁰G = G`, and
`f : G → ℂ` smooth, compactly supported and bi-`K`-finite such that, for every admissible
Hilbert representation `π` whose Harish-Chandra module has finite length, `∫_K φ(k) π(k) dk` and
`∫_G f(g) π(g) dμ(g)` are trace class with the same trace. Then
(ii) at every regular `γ` that is not elliptic regular, the orbital integral of `f` is `0`,
for all orbital measure data;
(iii) at every elliptic regular `k ∈ K`, `m · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)` for all
orbital measure data whose centralizer measure has total mass `m`. The determinant is
written as the determinant on `𝔤` of `1 − Ad(k) ∘ P`, `P` the projection onto `𝔭` along
`𝔨`; as `Ad(k)` preserves `𝔨` and `𝔭`, it is `det(1 − Ad(k) | 𝔭)`. -/
def RegularizedMeasureOrbitalStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → ConnectedSpace G → R.zeroGroup = ⊤ →
  (∃ γ : G, R.IsEllipticRegular γ) →
  ∀ φ : G → ℂ, Continuous (fun k : R.maximalCompact => φ k) →
    (∀ k x : R.maximalCompact, φ ((k : G) * x * (k : G)⁻¹) = φ x) →
    (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => φ ((k : G) * x))).FG →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ f : G → ℂ,
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) →
    HasCompactSupport f →
    (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => f ((p.1 : G) * g * (p.2 : G)))).FG →
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
        ∃ c : ℂ, HasTraceOn V.action R.maximalCompact R.maximalCompactHaar φ c ∧
          HasTraceOn V.action R.zeroGroup μ f c) →
    (∀ γ : R.zeroGroup, R.IsRegular (γ : G) → ¬ R.IsEllipticRegular (γ : G) →
      ∀ m : OrbitalMeasureData μ γ, orbitalIntegralOn m (fun x : R.zeroGroup => f x) = 0) ∧
    (∀ (γ : R.zeroGroup) (k : R.maximalCompact), (k : G) = γ → R.IsEllipticRegular (γ : G) →
      ∀ m : OrbitalMeasureData μ γ,
        (((m.centralizer Set.univ).toReal *
            LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
              (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
                (R.pSpace.subtype ∘ₗ
                  Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
                    R.isCompl_realKAlgebra_pSpace.symm)) : ℝ) : ℂ) *
          orbitalIntegralOn m (fun x : R.zeroGroup => f x) = φ k)

end Langlands.RealReductive
