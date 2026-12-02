import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.GroupTheory.MaximalCommutativeSubgroup

/-! # The dimension of the Whittaker functionals on a genuine principal series -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Lemma I.3.2, for a cover of `GL_{r+1}` by the `n`-th roots of unity
given by any central cocycle with a local splitting topology: for a maximal commutative
subgroup `Ω` of the torus preimage and a continuous character `ω` of `Ω` agreeing with `ε` on
the coefficients, `Ω` has finite index and the Whittaker functionals on the genuine principal
series induced from `ω` form a space whose dimension is that index. -/
def KPWhittakerDimensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ψ : UnitaryAdditiveCharacter F)
    (Ω : Subgroup (leviPreimage (BlockShape.singletons (r + 1)) σ))
    (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons (r + 1)) σ a)
    Continuous ω →
    ∀ hω : ∀ a, ω ⟨_, hΩι a⟩ = ε.val a,
      Ω.FiniteIndex ∧
        Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω hω).obj.representation) = Ω.index

end Langlands.KazhdanPatterson
