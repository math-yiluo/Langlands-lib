import Langlands.Representation.Archimedean.SmoothVectors

/-! # Transport of Whittaker functionals by a smooth group automorphism -/

open scoped Manifold ContDiff

namespace Langlands.Archimedean

universe u h g w

/-- A bounded equivalence implementing a smooth automorphism of the group
acts on smooth vectors and pulls back Whittaker functionals with their continuity
for the derivative seminorms. The subgroup and character can change. -/
def WhittakerAutomorphismStatement : Prop :=
  ∀ {𝔤 : Type u} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {H : Type h} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : G →* (E →L[ℂ] E)) (θ : MulAut G),
    ContMDiff I I ∞ (θ : G → G) → ContMDiff I I ∞ (θ.symm : G → G) →
    ∀ U : E ≃L[ℂ] E, (∀ g v, U (π g v) = π (θ g) (U v)) →
      ∃ T : smoothVectors I π ≃ₗ[ℂ] smoothVectors I π,
        (∀ v, (T v).val = U v.val) ∧
        (∀ Xs v, iteratedLieDerivative I π Xs (T v).val =
          U (iteratedLieDerivative I π
            (Xs.map (mfderiv I I (θ.symm : G → G) 1)) v.val)) ∧
        ∀ (N N' : Subgroup G) (χ : N →* ℂˣ) (χ' : N' →* ℂˣ),
          (∀ n : N, ∃ n' : N', θ n.val = n'.val ∧ χ n = χ' n') →
          ∀ ℓ : smoothVectors I π →ₗ[ℂ] ℂ,
            IsWhittakerFunctional I π N' χ' ℓ →
            IsWhittakerFunctional I π N χ (ℓ.comp T.toLinearMap)

end Langlands.Archimedean
