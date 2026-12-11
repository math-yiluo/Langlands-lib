import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.Regular

/-!
# Without elliptic regular elements, every `Ad(k)`, `k ∈ K⁰`, fixes a vector of `𝔭`

For a group `G` of the linear class without elliptic regular elements (no compact Cartan
subgroup), every element `k` of the identity component `K⁰` of the maximal compact subgroup fixes
a non-zero vector of `𝔭` under the adjoint action. Then `det(1 − Ad(k) | 𝔭) = 0` on `K⁰`; when
`G` is connected, `K = K⁰` and the Euler–Poincaré measure `tr F(k) · det(1 − Ad(k) | 𝔭) dk` is
zero.
-/

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Without elliptic regular elements, every `Ad(k)`, `k ∈ K⁰`, fixes a non-zero vector of
`𝔭`.** Let `R : RealReductiveGroup 𝔸 G` and suppose that no element of `G` is elliptic regular.
Then for every `k` in the identity component of `K = R.maximalCompact` there is a non-zero
`X ∈ 𝔭` with `Ad(k) X = X`.

Let `T` be a maximal torus of `K⁰` containing `k`, with Lie algebra `𝔱`. The centralizer of `𝔱`
in `𝔤` is `θ`-stable, hence `𝔱 ⊕ 𝔞` with `𝔞 = 𝔷_𝔭(𝔱)`. If `𝔞 = 0`, then `𝔱` is a Cartan
subalgebra, a generic `t ∈ T` is regular with centralizer contained in `K` (Cartan
decomposition), so `t` is elliptic regular. Hence `𝔞 ≠ 0`, and `Ad(k)` fixes `𝔞` pointwise. -/
def NonEllipticFixedVectorStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  (¬ ∃ γ : G, R.IsEllipticRegular γ) →
  ∀ k : R.maximalCompact, k ∈ connectedComponent (1 : R.maximalCompact) →
    ∃ X ∈ R.pSpace, X ≠ 0 ∧ R.maximalCompactAdjoint k X = X

end Langlands.RealReductive
