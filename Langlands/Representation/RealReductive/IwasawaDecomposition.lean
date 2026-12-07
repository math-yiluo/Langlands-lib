import Langlands.Representation.RealReductive.CartanDecomposition
import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Iwasawa decomposition of a linear real reductive group

For a maximal abelian subspace `𝔞` of `R.pSpace`, a regular `H ∈ 𝔞` specifies
the positive restricted roots by evaluation at `H`. The sum `𝔫` of their root
spaces is the sum of the positive eigenspaces of `ad H`.

Following Wallach, *Real Reductive Groups I* (1988), §§2.1.6–2.1.7 and
Theorem 2.1.8(2) (printed pp. 44–46), `IwasawaDecompositionStatement` states
that `(X, Y, k) ↦ exp X exp Y k` is a smooth diffeomorphism and a homeomorphism
from `𝔞 × 𝔫 × K` to `G` in the linear case.
-/

noncomputable section

open scoped Manifold ContDiff Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A maximal Lie subalgebra of `R.lieAlgebra` among the abelian ones contained in `R.pSpace`.
An abelian subspace is closed under the bracket, so this is maximality among abelian subspaces. -/
def IsMaximalAbelianSubspace (a : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  Maximal (fun b : LieSubalgebra ℝ R.lieAlgebra => b.toSubmodule ≤ R.pSpace ∧ IsLieAbelian b) a

/-- `H` is regular in `a` when its centralizer in `R.lieAlgebra` is the centralizer of `a`. -/
def IsRestrictedRegular (a : LieSubalgebra ℝ R.lieAlgebra) (H : a) : Prop :=
  ∀ Y : R.lieAlgebra, ⁅(H : R.lieAlgebra), Y⁆ = 0 ↔
    ∀ X : a, ⁅(X : R.lieAlgebra), Y⁆ = 0

/-- The sum of the positive real eigenspaces of `ad H` on `R.lieAlgebra`. For regular `H`
in a maximal abelian subspace of `R.pSpace`, this is the sum of the positive restricted
root spaces for the positive system determined by `H` (Wallach 1988, §2.1.6). -/
def iwasawaNilpotentSpace (H : R.lieAlgebra) : Submodule ℝ R.lieAlgebra :=
  ⨆ μ : {μ : ℝ // 0 < μ}, (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace μ.val

/-- The Iwasawa multiplication map in exponential coordinates. -/
def iwasawaMap (a : LieSubalgebra ℝ R.lieAlgebra) (H : a)
    (x : a × R.iwasawaNilpotentSpace (H : R.lieAlgebra) × R.maximalCompact) : G :=
  R.exp (x.1 : R.lieAlgebra) * R.exp (x.2.1 : R.lieAlgebra) * (x.2.2 : G)

end RealReductiveGroup

/-- **The Iwasawa decomposition of a linear real reductive group** (Wallach 1988,
§§2.1.6–2.1.7 and Theorem 2.1.8(2)). For each maximal abelian subspace `a` of `R.pSpace`
and each regular `H : a`, the map `(X, Y, k) ↦ R.exp X * R.exp Y * k` from
`a × R.iwasawaNilpotentSpace H × R.maximalCompact` to `G` is a homeomorphism
and a `C^∞` diffeomorphism. The factors `a` and `R.iwasawaNilpotentSpace H` have their
real vector-space charts. The compact factor and `G` use the exponential charts of
`CartanDecompositionStatement`. -/
def IwasawaDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (a : LieSubalgebra ℝ R.lieAlgebra), R.IsMaximalAbelianSubspace a →
    ∀ H : a, R.IsRestrictedRegular a H →
      let n := R.iwasawaNilpotentSpace (H : R.lieAlgebra)
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      letI := R.compactChartedSpace
      (∃ Φ : (a × n × R.maximalCompact) ≃ₜ G, ⇑Φ = R.iwasawaMap a H) ∧
        ∃ Ψ : Diffeomorph (𝓘(ℝ, a).prod (𝓘(ℝ, n).prod 𝓘(ℝ, R.compactLieAlgebra)))
            𝓘(ℝ, R.lieAlgebra) (a × n × R.maximalCompact) G ∞,
          ⇑Ψ = R.iwasawaMap a H

end Langlands.RealReductive
