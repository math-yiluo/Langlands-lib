import Langlands.Representation.RealReductive.HarishChandraModule

/-!
# Existence of the Harish-Chandra module of a Fréchet representation

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`
and a Fréchet representation `π` of `G` on `V`, the smooth `K`-finite vectors
`V_K ∩ V^∞ = harishChandraSpace R π` are stable under `π(k)`, `k ∈ K`, and under the
derivatives `dπ(X)`, `X ∈ 𝔤`; the complex-linear extension of `X ↦ dπ(X)` to
`𝔤_ℂ = ℂ ⊗_ℝ 𝔤` is a Lie algebra homomorphism; and with the restricted action of `K` this is
a `(𝔤_ℂ, K)`-module for `R.harishChandraPair`. The proposition
`HarishChandraModuleExistsStatement` asserts the existence of such actions `(ρ, dπ)`, in the
form `IsHarishChandraModuleOf R π ρ dπ`. This module states the proposition and does not
prove it.

Sources: A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., AMS, 2000, 0.2.3–0.2.6, printed pp. 3–4
(`V^∞` is stable under `G` and carries the derived action of `𝔤`; `V_K ∩ V^∞` is stable
under `𝔤`; it is a `(𝔤, K)`-module); A. W. Knapp, *Representation Theory of Semisimple
Groups*, Princeton, 1986, Propositions 3.9 and 3.11, printed pp. 53–54, and Proposition 8.5,
printed p. 208.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- **Every Fréchet representation of a linear real reductive group has a Harish-Chandra
module** (Borel–Wallach 2000, 0.2.4 and 0.2.6, printed pp. 3–4). For every linear real
reductive group `R : RealReductiveGroup 𝔸 G` and every Fréchet representation `π` of `G`,
there are a representation `ρ` of `K = R.maximalCompact` and a complex Lie algebra action
`dπ` of `𝔤_ℂ = R.complexLieAlgebra` on the smooth `K`-finite vectors
`harishChandraSpace R π = V_K ∩ V^∞` such that `ρ(k)` is the restriction of `π(k)`,
`dπ(1 ⊗ X)` is the restriction of the derivative `lieDerivativeFrechet R π X`, and `(ρ, dπ)`
is a `(𝔤_ℂ, K)`-module for `R.harishChandraPair` (`IsHarishChandraModuleOf R π ρ dπ`). -/
def HarishChandraModuleExistsStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G),
    ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
      IsHarishChandraModuleOf R π ρ dπ

end Langlands.RealReductive
