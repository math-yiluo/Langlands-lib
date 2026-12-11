import Langlands.Representation.RealReductive.EulerPoincarePrincipleStatement
import Langlands.Representation.RealReductive.KFiniteMultiplierStatement

/-!
# Euler–Poincaré functions from Casimir multipliers

The Casimir multipliers of `KFiniteMultiplierStatement`, applied to the Euler–Poincaré measure
of `EulerPoincarePrincipleStatement`, give smooth bi-`K`-finite functions supported near `K`
whose traces are the Euler–Poincaré numbers. This file states that implication.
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

/-- **Euler–Poincaré functions from the multipliers** (design item S11.0d). If the Casimir
multipliers exist (`KFiniteMultiplierStatement`), the Euler–Poincaré principle holds
(`EulerPoincarePrincipleStatement`) and `G` is of inner type (`R.IsInnerType`), then for every
finite-dimensional continuous representation `F` of `G` with Harish-Chandra module
`(ρF, dF)`, every Haar measure `μ` on `G` and every neighbourhood `W` of `K`, there is a
smooth, compactly supported, bi-`K`-finite `f : G → ℂ` with support in `W` such that for every
admissible Hilbert representation `π` whose Harish-Chandra module `(ρ, dπ)` has finite
length, `π(f) = ∫ f(g) π(g) dμ(g)` is trace class with trace `ep(𝔤, K; π ⊗ F)`. This is
clause (i) of `EulerPoincareOrbitalStatement`, for every group of the linear class of inner
type.

The inner type is the setting of the sources (Harish-Chandra's class). It is needed because
clause (M1) of `KFiniteMultiplierStatement` computes traces only on modules on which the
whole centre of `U(𝔤_ℂ)` acts by scalars, and without inner type an irreducible admissible
representation need not have this property: for `G = O(2)` the centre is `ℂ[X]`, and `X` acts
on each two-dimensional irreducible representation with the two eigenvalues `±in`, `n ≥ 1`. -/
def EulerPoincareFunctionReductionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  KFiniteMultiplierStatement.{u, v, w} R → EulerPoincarePrincipleStatement.{u, v, w, w₂} R →
  R.IsInnerType →
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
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
        HasTraceOn V.action (⊤ : Subgroup G) μ f (R.eulerPoincare ρ dπ ρF dF)

end Langlands.RealReductive
