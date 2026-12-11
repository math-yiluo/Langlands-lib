import Langlands.Representation.RealReductive.CasimirMultiplier

/-!
# The trace form is a Casimir form

For a linear real reductive group `G ⊆ 𝔸ˣ` with Cartan involution `X ↦ X†` of the algebra `𝔸`,
the form `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` (`involutionInvariantForm R.dagger`) restricted
to `𝔤 = R.lieAlgebra` is symmetric, invariant under `Ad(G)`, negative definite on `𝔨₀` and
positive definite on `𝔭`: it is a `RealReductiveGroup.CasimirForm`. This module states it.
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The trace form is a Casimir form.** For a linear real reductive group `R` there is a
Casimir form `B` of `R` (symmetric, `Ad(G)`-invariant, negative definite on `𝔨₀` and positive
definite on `𝔭`) whose form is `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` on `𝔤 = R.lieAlgebra`,
`†` the Cartan involution `R.dagger`. -/
def TraceCasimirFormStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∃ B : R.CasimirForm, ∀ X Y : R.lieAlgebra,
    B.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸)

end Langlands.RealReductive
