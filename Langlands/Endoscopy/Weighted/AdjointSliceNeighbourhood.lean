import Langlands.Endoscopy.Weighted.ToralOrbitClosed

/-! # Adjoint translates of a transversal linear slice over a local field -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u

attribute [local instance] actualDescentLieTop

/-- For a smooth affine group over a nonarchimedean local field, let a linear subspace `V` of the
rational Lie algebra contain `y` and span the Lie algebra together with the range of `ad y`.
Then the rational adjoint translates of the points of `V` lying in any given neighbourhood of `y`
fill a neighbourhood of `y` in the module topology. -/
def AdjointSliceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    (y : Space G) (V : Submodule F (Space G)), y ∈ V →
    V ⊔ LinearMap.range (LieAlgebra.ad F (Space G) y) = ⊤ →
    ∀ M ∈ 𝓝 y, {z : Space G | ∃ g : rationalPoints G, ∃ v ∈ V, v ∈ M ∧ g • v = z} ∈ 𝓝 y

end Langlands.Endoscopy.Weighted.RationalLie
