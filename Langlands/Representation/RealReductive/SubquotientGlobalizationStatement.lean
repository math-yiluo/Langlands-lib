import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement

/-! # Hilbert globalization of a subquotient of a Harish-Chandra module -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

/-- In inner type, let `π` be an admissible Hilbert representation on which the maximal
compact subgroup acts unitarily. A module that is a subquotient of its Harish-Chandra
module, through an injective intertwiner from `W` and a surjective intertwiner from `W`,
is equivalent to the Harish-Chandra module of an admissible Hilbert representation on
which the maximal compact subgroup acts unitarily. -/
def SubquotientGlobalizationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (π : HilbertRepresentation.{v, w} G),
      Langlands.Archimedean.IsAdmissible π.action R.maximalCompact →
      (∀ (k : R.maximalCompact) (x y : π.Space),
        ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
        (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
        (W : GKModule.{u, v, w'} R) (X : GKModule.{u, v, w''} R)
        (i : W.Space →ₗ[ℂ] (GKModule.ofRepresentation π.toFrechet ρ dπ h).Space)
        (q : W.Space →ₗ[ℂ] X.Space),
        W.IsIntertwiner (GKModule.ofRepresentation π.toFrechet ρ dπ h) i →
        Function.Injective i → W.IsIntertwiner X q → Function.Surjective q →
        ∃ (π' : HilbertRepresentation.{v, w} G)
          (ρ' : Representation ℂ R.maximalCompact (harishChandraSpace R π'.toFrechet))
          (dπ' : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π'.toFrechet))
          (h' : IsHarishChandraModuleOf R π'.toFrechet ρ' dπ'),
          Langlands.Archimedean.IsAdmissible π'.action R.maximalCompact ∧
            (∀ (k : R.maximalCompact) (x y : π'.Space),
              ⟪π'.action (k : G) x, π'.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
            X.IsEquivalent (GKModule.ofRepresentation π'.toFrechet ρ' dπ' h')

end Langlands.RealReductive
