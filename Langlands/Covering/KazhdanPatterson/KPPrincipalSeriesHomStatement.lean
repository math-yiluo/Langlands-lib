import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.Covering.KazhdanPatterson.TorusWeylTwist
import Langlands.GroupTheory.MaximalCommutativeSubgroup

/-! # Homomorphisms between genuine principal series of covers of `GL` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Proposition I.2.2, for a cover of `GL_r` by the `n`-th roots of unity
given by any central cocycle with a local splitting topology. Let `Ω` be a maximal commutative
subgroup of the torus preimage and `ω₁'`, `ω₂'` continuous characters of `Ω` agreeing with `ε`
on the coefficients, with restrictions `ω₁`, `ω₂` to the centre of the torus preimage. If `ω₁`
is regular, the intertwiners between the genuine principal series induced from `ω₁'` and from
`ω₂'` form a space of dimension at most one, and of dimension one exactly when `ω₂` is a Weyl
twist of `ω₁`. -/
def KPPrincipalSeriesHomStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
    (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω₁' ω₂' : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
    let ω₁ := ω₁'.comp (Subgroup.inclusion hΩ.center_le)
    let ω₂ := ω₂'.comp (Subgroup.inclusion hΩ.center_le)
    Continuous ω₁' → Continuous ω₂' →
    ∀ (hω₁ : ∀ a, ω₁' ⟨_, hΩι a⟩ = ε.val a) (hω₂ : ∀ a, ω₂' ⟨_, hΩι a⟩ = ε.val a),
      IsKPRegular σ ω₁ →
        Module.rank ℂ ((kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₁' hω₁).obj ⟶
            (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₂' hω₂).obj) ≤ 1 ∧
          (Module.rank ℂ ((kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₁' hω₁).obj ⟶
              (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₂' hω₂).obj) = 1 ↔
            ∃ (w : Equiv.Perm (Fin r)) (g : σ.Extension)
              (hg : projection σ g = GeneralLinear.permutation r F w),
              kpWeylTwist σ hg ω₁ = ω₂)

end Langlands.KazhdanPatterson
