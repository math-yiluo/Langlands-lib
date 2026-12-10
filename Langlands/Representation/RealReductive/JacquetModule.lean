import Langlands.Representation.RealReductive.ComplexNilradical

/-!
# The contravariant Jacquet module of a `(𝔤_ℂ, K)`-module

For a parabolic pair `P` of a linear real reductive group `R`, with complexified nilradical
`𝔫_ℂ = P.complexNilradical`, and a `(𝔤_ℂ, K)`-module `X` with the subspaces
`𝔫^k X = X.nilradicalPower P k` (module `Langlands.Representation.RealReductive.ComplexNilradical`),
this file defines

* `GKModule.jacquetModule`: the subspace `X^*[𝔫]` of the algebraic dual of `X` formed by the
  linear forms that vanish on some `𝔫^k X` (Wallach 1988, 4.1.4, printed p. 110, where it is
  written `{μ ∈ V^* | 𝔫^k μ = 0 for some k}`; it is the union of the duals `(X / 𝔫^k X)^*`);
* `GKModule.IsLieStableDual` and `GKModule.JacquetSubmodules`: the subspaces of the dual stable
  under the transposes `λ ↦ λ ∘ π(Y)` of the Lie operators, and the lattice of those contained
  in `X^*[𝔫]`, on which the finite length of the Jacquet module is stated.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- The contravariant Jacquet module `X^*[𝔫]`: the linear forms on `X` that vanish on
`𝔫^k X` for some `k`, that is, the union of the duals `(X / 𝔫^k X)^*`
(Wallach 1988, 4.1.4–4.1.5, printed pp. 110–111). -/
noncomputable def jacquetModule (X : GKModule.{u, v, w} R) (P : ParabolicPair R) :
    Submodule ℂ (Module.Dual ℂ X.Space) :=
  ⨆ k : ℕ, (GKModule.nilradicalPower P X k).dualAnnihilator

/-- A subspace of the dual of `X` is stable under the transposes `λ ↦ λ ∘ π(Y)` of the Lie
operators `π(Y)`, `Y ∈ 𝔤_ℂ`; these are, up to sign, the operators of the contragredient
action of `𝔤_ℂ`. -/
def IsLieStableDual (X : GKModule.{u, v, w} R) (W : Submodule ℂ (Module.Dual ℂ X.Space)) :
    Prop :=
  ∀ (Y : R.complexLieAlgebra), ∀ l ∈ W, l ∘ₗ X.lieAction Y ∈ W

/-- The `𝔤_ℂ`-stable subspaces of the dual of `X` contained in the Jacquet module `X^*[𝔫]`,
ordered by inclusion. -/
abbrev JacquetSubmodules (X : GKModule.{u, v, w} R) (P : ParabolicPair R) :=
  {W : Submodule ℂ (Module.Dual ℂ X.Space) // W ≤ X.jacquetModule P ∧ X.IsLieStableDual W}

end GKModule

end Langlands.RealReductive
