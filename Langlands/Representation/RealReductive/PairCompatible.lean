import Langlands.Representation.RealReductive.Pair

/-!
# Compatibility of the pair `(𝔤_ℂ, K)` of a linear real reductive group

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, the module
`Langlands.Representation.RealReductive.Pair` defines the pair data
`R.harishChandraPair : HarishChandraPair R.maximalCompact R.complexLieAlgebra`: the complexified
Lie algebra `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` of `𝔤 = R.lieAlgebra`, the subalgebra `𝔨 = R.kAlgebra`, the real
form `1 ⊗ 𝔤`, the adjoint action `Ad(k) = 1 ⊗ (X ↦ k X k⁻¹)` of `K = R.maximalCompact`, and the
tangent relation `R.IsPairTangent` of curves in `K` (differentiability at `0` of the curve in
`𝔸`).

This module states `HarishChandraPairCompatibleStatement`: for every such `R`, the pair data
satisfy the compatibility conditions `Langlands.Archimedean.HarishChandraPair.IsCompatible`.
These are the formal counterparts of the conditions (i)–(iii) of a pair in Knapp–Vogan,
*Cohomological Induction and Unitary Representations* (1995), (1.64), printed p. 67, for the
pair of a real Lie group as in (1.65), same page, together with the conditions on the real
form. The module does not prove the statement; `PairCompatible.md` explains why each condition
holds.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- **The pair of a linear real reductive group is compatible** (Knapp–Vogan 1995, (1.64) and
(1.65), printed p. 67; Wallach 1988, 2.1.1, 2.1.4 and 2.1.5, printed pp. 42–44). For every
linear real reductive group `R : RealReductiveGroup 𝔸 G`, the pair data `R.harishChandraPair`
(complexified Lie algebra `ℂ ⊗_ℝ R.lieAlgebra`, group `K = R.maximalCompact`, subalgebra
`R.kAlgebra`, real form `1 ⊗ R.lieAlgebra`, adjoint action `R.pairAdjoint`, tangent relation
`R.IsPairTangent`) satisfy `HarishChandraPair.IsCompatible`:

* `1 ⊗ R.lieAlgebra` is a real Lie subalgebra of `ℂ ⊗_ℝ R.lieAlgebra` spanning it over `ℂ`
  and meeting its multiple by `i` only in `0`, and `Ad(k)` preserves it;
* every tangent curve passes through `1`, its tangent vector lies in `R.kAlgebra` and in
  `1 ⊗ R.lieAlgebra`, and the tangent vectors span `R.kAlgebra` over `ℂ`;
* if `γ` has tangent vector `x`, then `t ↦ k γ(t) k⁻¹` has tangent vector `Ad(k) x`;
* if `γ` has tangent vector `x`, then for every `y` and every complex-linear functional `ℓ`,
  `t ↦ ℓ (Ad(γ t) y)` has derivative `ℓ ⁅x, y⁆` at `0`. -/
def HarishChandraPairCompatibleStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.harishChandraPair.IsCompatible

end Langlands.RealReductive
