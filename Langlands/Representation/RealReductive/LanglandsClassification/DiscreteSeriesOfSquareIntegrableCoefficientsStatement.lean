import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Discrete series from square-integrable coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Square-integrable coefficients give a discrete series** (Borel–Wallach 2000, IV.1.9,
printed pp. 77–78, in the case `⁰G = G`): let `X` be an irreducible admissible
`(𝔤_ℂ, K)`-module isomorphic to the Harish-Chandra module of a Hilbert representation `π`
whose smooth `K`-finite matrix coefficients `g ↦ ⟪x, π(g) y⟫` are square integrable on
`⁰G = R.zeroGroup` for a Haar measure. Then `X` is the Harish-Chandra module of an
irreducible discrete series representation `σ`, in any carrier universe. -/
def DiscreteSeriesOfSquareIntegrableCoefficientsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
    μ.IsHaarMeasure →
  ∀ (X : GKModule.{u, v, w'} R), X.IsIrreducible → X.IsAdmissible →
  ∀ (π : HilbertRepresentation.{v, z} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ),
    X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h) →
    (∀ x y : harishChandraSpace R π.toFrechet,
      MemLp (fun g : R.zeroGroup => @inner ℂ π.Space _ (x : π.toFrechet.Space)
        (π.action (g : G) (y : π.toFrechet.Space))) 2 μ) →
    ∃ σ : HilbertRepresentation.{v, w} G,
      let V := σ.toFrechet
      let Y := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
        (isHarishChandraModuleOf_harishChandra R V)
      R.IsIrreducibleDiscreteSeries σ ∧ X.IsEquivalent Y

end Langlands.RealReductive
