import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # Frobenius reciprocity for a minimal principal series -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace

universe u v w w'

/-- For a minimal parabolic pair `P = M A N`, a linear map `S` from a `(𝔤_ℂ, K)`-module `X` to the
inducing space `σ` that kills `𝔫 X`, intertwines the action of `M ∩ K` with `σ`, and on which
`H ∈ 𝔞` acts by `(ν + ρ)(H)`, is the evaluation at the identity of an intertwiner `T` into the
Harish-Chandra module of the principal series of `(σ, ν)`. In the compact picture,
`T x (k) = S (k⁻¹ x)` for almost every `k ∈ K`, where `(T x).1.1` is the element of
`L²(K, σ)` underlying the smooth `K`-finite vector `T x`. -/
def MinimalPrincipalSeriesFrobeniusStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), P.IsMinimal →
    ∀ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (X : GKModule.{u, v, w} R)
      (S : X.Space →ₗ[ℂ] d.inducing.Space),
      (∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
        ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0) →
      (∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
        S (X.compactAction ⟨m, hm⟩ x) = d.inducing.action m (S x)) →
      (∀ (H : P.splitPart) (x : X.Space),
        S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
          (d.exponent H + (P.rho H : ℂ)) • S x) →
      ∀ W : d.HarishChandraModule, ∃ T : X.Space →ₗ[ℂ] W.toGKModule.Space,
        X.IsIntertwiner W.toGKModule T ∧
        ∀ x : X.Space,
          ⇑((T x).1.1 : Lp d.inducing.Space 2 R.maximalCompactHaar)
            =ᵐ[R.maximalCompactHaar] fun k => S (X.compactAction k⁻¹ x)

end Langlands.RealReductive
