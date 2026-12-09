import Langlands.Representation.RealReductive.Pair
import Mathlib.LinearAlgebra.Trace

/-!
# `(𝔤, K)`-cohomology with coefficients and Euler–Poincaré numbers

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with maximal compact subgroup
`K = R.maximalCompact`, a `(𝔤_ℂ, K)`-module `(ρ, π)` on `V` and a second one `(σK, σ)` on `W`
(in the statements, a finite-dimensional representation of `G`), this module defines

* `R.cohomologyWithCoefficients ρ π σK σ q = H^q(𝔤, K; V ⊗ W)`, the relative Lie algebra
  cohomology of the pair `R.harishChandraPair` with coefficients in the tensor product
  (Borel–Wallach 2000, I.5, printed pp. 16–18), as the Library's
  `HarishChandraPair.tensorCohomology`;
* `R.eulerPoincare ρ π σK σ = ∑_q (-1)^q dim H^q(𝔤, K; V ⊗ W)`, the sum over the degrees
  `0, …, dim_ℂ 𝔤_ℂ` (cochains of higher degree vanish);
* for a twist, the predicate `R.IsTwistedCohomologyOperator ρ π σK σ L A q T`, for a linear
  map `L` of `𝔤_ℂ` applied to the arguments of cochains and a linear map `A` of `V ⊗ W`: for
  all cocycles `c`, `c'` with `c' = A ∘ c ∘ Λ^q L`, the linear map `T` of `H^q` sends the
  class of `c` to the class of `c'`. For an automorphism `α` of `G` preserving `K` and `A`
  with `A ∘ r(g) = r(α g) ∘ A` on the coefficients, transport of structure takes
  `L = d(α⁻¹)`; for an involution `θ` this is `dθ`, and the cochain map is Clozel's action
  `θλ(X) = (I_θ ⊗ θ_ξ)(λ(θX))` (Clozel 1991, §3.2, printed pp. 110–111);
* `R.HasTwistedEulerPoincare ρ π σK σ L A e`: such operators exist in every degree and
  `e = ∑_q (-1)^q tr(T_q | H^q)`, the twisted Euler–Poincaré number
  `ep(θ, V ⊗ W; I, θ_W)` of Labesse 1991, §7, Proposition 12, printed p. 615.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

variable {V : Type w₁} [AddCommGroup V] [Module ℂ V] {W : Type w₂} [AddCommGroup W]
  [Module ℂ W]

/-- **`H^q(𝔤, K; V ⊗ W)`**: the relative Lie algebra cohomology of the pair
`R.harishChandraPair = (𝔤_ℂ, K)` with coefficients in `V ⊗ W`, on which `K` acts by
`ρ(k) ⊗ σK(k)` and `X ∈ 𝔤_ℂ` by `π(X) ⊗ 1 + 1 ⊗ σ(X)` (Borel–Wallach 2000, I.5). -/
abbrev cohomologyWithCoefficients (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) : Type _ :=
  R.harishChandraPair.tensorCohomology ρ π σK σ q

/-- **The Euler–Poincaré number** `ep(𝔤, K; V ⊗ W) = ∑_q (-1)^q dim H^q(𝔤, K; V ⊗ W)`, over
the degrees `q ≤ dim_ℂ 𝔤_ℂ`, as a complex number. `Module.finrank` is `0` on an
infinite-dimensional space; the statements use it where the cohomology is finite-dimensional
(admissible modules of finite length tensored with finite-dimensional ones). -/
def eulerPoincare (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) : ℂ :=
  ∑ q ∈ Finset.range (Module.finrank ℂ R.complexLieAlgebra + 1),
    (-1 : ℂ) ^ q * (Module.finrank ℂ (R.cohomologyWithCoefficients ρ π σK σ q) : ℂ)

/-- **The operator induced by a twist on cohomology.** Let `L` be a linear map of `𝔤_ℂ`,
applied to the Lie algebra arguments of cochains, and `A` a linear map of `V ⊗ W`. The
predicate says: for every pair of cocycles `c`, `c'` of degree `q` with
`c' = A ∘ c ∘ Λ^q L`, that is `c'(X₁, …, X_q) = A (c (L X₁, …, L X_q))`, the linear map `T`
of `H^q(𝔤, K; V ⊗ W)` sends the class of `c` to the class of `c'`.

For an automorphism `α` of `G` preserving `K`, acting on the coefficients by an `A` with
`A ∘ r(k) = r(α k) ∘ A` for the action `r` of `K` and `A ∘ r(X) = r(dα X) ∘ A` for the action
of `𝔤_ℂ` (as the action of `α` in a representation of `G ⋊ ⟨α⟩` does), transport of
structure takes `L = d(α⁻¹)`, the differential of the inverse. Then `c ↦ A ∘ c ∘ Λ^q L`
sends cocycles to cocycles and coboundaries to coboundaries, so a `T` with this property
exists and is unique: it is the map induced on cohomology. For an involution `θ`, the case
of the statements, `d(θ⁻¹) = dθ`. -/
def IsTwistedCohomologyOperator (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) (A : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W)
    (q : ℕ)
    (T : R.cohomologyWithCoefficients ρ π σK σ q →ₗ[ℂ]
      R.cohomologyWithCoefficients ρ π σK σ q) : Prop :=
  ∀ c c' : R.harishChandraPair.cocycles (ρ.tprod σK) (lieTensorRepresentation π σ) q,
    (c' : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] W) =
        A.compAlternatingMap
          ((c : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] W).compLinearMap L) →
      T (Submodule.Quotient.mk c) = Submodule.Quotient.mk c'

/-- **The twisted Euler–Poincaré number** `ep(α, V ⊗ W; A) = e`: in every degree `q` there is
a linear map `T_q` of `H^q(𝔤, K; V ⊗ W)` with `IsTwistedCohomologyOperator … L A q T_q`
(classes of cocycles `c` go to classes of `A ∘ c ∘ Λ^q L`), and `e = ∑_q (-1)^q tr T_q` over
the degrees `q ≤ dim_ℂ 𝔤_ℂ` (Labesse 1991, Proposition 12, with `L = d(α⁻¹)`; Clozel 1991,
§3.2, with `L = dθ` for an involution `θ`). The trace is `LinearMap.trace`, which is `0`
unless the space is finite free. -/
def HasTwistedEulerPoincare (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σK : Representation ℂ R.maximalCompact W)
    (σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) (A : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W)
    (e : ℂ) : Prop :=
  ∃ T : (q : ℕ) → R.cohomologyWithCoefficients ρ π σK σ q →ₗ[ℂ]
      R.cohomologyWithCoefficients ρ π σK σ q,
    (∀ q, R.IsTwistedCohomologyOperator ρ π σK σ L A q (T q)) ∧
      e = ∑ q ∈ Finset.range (Module.finrank ℂ R.complexLieAlgebra + 1),
        (-1 : ℂ) ^ q * LinearMap.trace ℂ _ (T q)

end RealReductiveGroup

end Langlands.RealReductive
