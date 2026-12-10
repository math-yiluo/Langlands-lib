import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement

/-!
# Elliptic Cartan subgroups, and a reduction of part (a′) of `DiscreteSeriesCartanCharacterStatement`

For `R : RealReductiveGroup 𝔸 G` and an elliptic Cartan subalgebra `𝔥` (`IsEllipticCartan`: θ-stable
of split rank `0`) with Cartan subgroup `B = R.cartanSubgroup 𝔥 ≤ ⁰G`, this module states three
facts of the structure theory of compact Lie groups, carried to `⁰G`:

* `EllipticCartanSubgroupExpStatement`: if `⁰G` is connected, every element of `B` is the
  exponential of an element of `𝔥 ∩ ⁰𝔤` (Knapp 1986, Theorem 4.19, printed p. 86, and
  Corollary 4.23, printed p. 87, for a maximal torus of the maximal compact subgroup);
* `EllipticCartanWeylSignStatement`: if `⁰G` is connected, for `n` in the normalizer of `B` and
  `P' = n · P` the imaginary signature `ε_I(P, P')` is `det(Ad(n)|_𝔥)` (Knapp 1986,
  Theorem 4.41, printed p. 101, and Proposition 4.11, printed p. 81);
* `CartanRootSpaceFinrankStatement`: the root spaces of a θ-stable Cartan subalgebra are
  one-dimensional (Wallach 1988, 0.2.1 (2), printed p. 5);

and the implication `DiscreteSeriesCartanParameterNumeratorReductionStatement`: for a given `R`,
these three statements imply part (a′) `DiscreteSeriesCartanParameterNumeratorStatement` of
`DiscreteSeriesCartanCharacterStatement`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **An elliptic Cartan subgroup of a connected `⁰G` is the image of the exponential map**
(Knapp 1986, Theorem 4.19, printed p. 86, and Corollary 4.23, printed p. 87). If `⁰G` is connected
and `𝔥` is an elliptic Cartan subalgebra (`IsEllipticCartan`), every element `b` of the Cartan
subgroup `B = R.cartanSubgroup 𝔥` of `⁰G` is `exp Y` for some `Y ∈ 𝔥 ∩ ⁰𝔤`
(`cartanZeroExp`). -/
def EllipticCartanSubgroupExpStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace R.zeroGroup →
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ b ∈ R.cartanSubgroup 𝔥, ∃ Y : R.cartanZeroLieAlgebra 𝔥, R.cartanZeroExp 𝔥 Y = b

/-- **The imaginary signature of a Weyl group element is its determinant** (Knapp 1986,
Theorem 4.41, printed p. 101, and Proposition 4.11, printed p. 81). If `⁰G` is connected, `𝔥` is
an elliptic Cartan subalgebra, `P` a positive system of its roots, `n` lies in the normalizer of
`B = R.cartanSubgroup 𝔥` in `⁰G` and `Ad(n)` maps `𝔥` into itself, and `P' = n · P`
(`IsConjugatePositiveSystem`), then `ε_I(P, P') = det(Ad(n)|_𝔥)` (`imaginarySignature`). -/
def EllipticCartanWeylSignStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace R.zeroGroup →
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ n ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup),
  ∀ (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule)
    (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 n P P' →
    R.imaginarySignature 𝔥 P P' =
      ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ)

/-- **Root spaces are one-dimensional** (Wallach 1988, 0.2.1 (2), printed p. 5). For a θ-stable
Cartan subalgebra `𝔥` (`IsThetaStableCartan`), the root space `𝔤_α ⊆ 𝔤_ℂ` of every root `α`
(`IsCartanRoot`) has complex dimension `1`. -/
def CartanRootSpaceFinrankStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
  ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement` from the structure of elliptic Cartan
subgroups.** For a given `R`, `EllipticCartanSubgroupExpStatement R`,
`EllipticCartanWeylSignStatement R` and `CartanRootSpaceFinrankStatement R` imply
`DiscreteSeriesCartanParameterNumeratorStatement R`. -/
def DiscreteSeriesCartanParameterNumeratorReductionStatement (R : RealReductiveGroup 𝔸 G) :
    Prop :=
  EllipticCartanSubgroupExpStatement R → EllipticCartanWeylSignStatement R →
    CartanRootSpaceFinrankStatement R → DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R

end Langlands.RealReductive
