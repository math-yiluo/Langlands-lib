import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Unitary.Basic

/-!
# Unitary globalization of infinitesimally unitary admissible modules

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`
and `𝔤_ℂ = R.complexLieAlgebra`, the proposition `UnitaryGlobalizationStatement` is
Harish-Chandra's theorem: a finitely generated admissible `(𝔤_ℂ, K)`-module `(ρ, π)` with a
positive definite `K`-invariant Hermitian form `b` that is skew under `𝔤` is the
Harish-Chandra module of a unitary representation `H` of `G` on a Hilbert space, through a
linear isomorphism `e` onto the smooth `K`-finite vectors of `H` that carries `b` to the inner
product (existence), and the pair `(H, e)` is unique up to a unitary `G`-isomorphism compatible
with the two maps `e` (uniqueness).

This module states the proposition and does not prove it.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Lemma 6.A.4.1 and
Theorem 6.A.4.2, printed pp. 220–224 (existence for connected `G`), Theorem 3.4.11, printed
pp. 85–86 (uniqueness through the analyticity of coefficients). The historical originals are
Harish-Chandra, *Representations of a semisimple Lie group on a Banach space I*, Trans. Amer.
Math. Soc. 75 (1953): Theorem 9, p. 233 (a quasi-simple irreducible Banach representation of a
connected semisimple group that is infinitesimally unitary is infinitesimally equivalent to a
unitary representation, unique up to equivalence) and Theorem 8, pp. 231–232 (two irreducible
unitary representations are equivalent if and only if they are infinitesimally equivalent);
Wallach's reference at 6.A.4.2 is to p. 231 of that paper.
-/

noncomputable section

open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w uK uL

/-- A `(𝔤, K)`-module `(ρ, π)` on `V` is finitely generated: some finite set of vectors lies
in no proper subspace stable under every `ρ(k)` and every `π(Y)`. -/
def IsFinitelyGeneratedGKModule {K : Type uK} [Group K] {L : Type uL} [LieRing L]
    [LieAlgebra ℂ L] {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ s : Set V, s.Finite ∧ ∀ W : Submodule ℂ V, s ⊆ (W : Set V) →
    (∀ (k : K), ∀ x ∈ W, ρ k x ∈ W) → (∀ (Y : L), ∀ x ∈ W, π Y x ∈ W) → W = ⊤

section Globalization

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- `(H, e)` is a **unitary globalization** of `(ρ, π, b)`: `H` is a unitary Hilbert
representation of `G`, and `e` is a linear isomorphism of `V` onto the smooth `K`-finite
vectors `harishChandraSpace R H.toFrechet` of `H` that carries `ρ(k)` to `H(k)`, `π(1 ⊗ Y)` to
the derivative `lieDerivativeFrechet R H.toFrechet Y` for `Y ∈ 𝔤`, and the form `b` to the
inner product of `H`. -/
def IsUnitaryGlobalization (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (b : Langlands.InvariantPositiveForm ρ)
    (H : HilbertRepresentation.{v, w} G) (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet) :
    Prop :=
  H.IsUnitary ∧
  (∀ (k : R.maximalCompact) (x : V),
    (e (ρ k x) : H.toFrechet.Space) = H.toFrechet.action (k : G) (e x)) ∧
  (∀ (Y : R.lieAlgebra) (x : V),
    (e (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) : H.toFrechet.Space) =
      lieDerivativeFrechet R H.toFrechet Y (e x)) ∧
  ∀ x y : V, @inner ℂ H.Space _ (e x : H.toFrechet.Space) (e y : H.toFrechet.Space) =
    b.inner x y

end Globalization

/-- **Harish-Chandra's unitary globalization theorem** (Wallach 1988, Lemma 6.A.4.1 and
Theorem 6.A.4.2, printed pp. 220–224, for connected `G`; historically Harish-Chandra 1953,
Theorems 8 and 9, pp. 231–233).
Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group,
`K = R.maximalCompact`, and `(ρ, π)` a `(𝔤_ℂ, K)`-module on `V` for `R.harishChandraPair`
(`R.IsGKModule ρ π`) that is admissible and finitely generated. Let `b` be a positive definite
`K`-invariant Hermitian form on `V` with `b(π(1 ⊗ Y) x, y) + b(x, π(1 ⊗ Y) y) = 0` for `Y ∈ 𝔤`
(the witness of `R.harishChandraPair.IsUnitarizable ρ π`).

* Existence: there is a unitary globalization `(H, e)` of `(ρ, π, b)`
  (`IsUnitaryGlobalization`).
* Uniqueness: for any two unitary globalizations `(H₁, e₁)` and `(H₂, e₂)` there is a unitary
  isomorphism `U` of the Hilbert spaces with `U H₁(g) = H₂(g) U` for all `g ∈ G` and
  `U (e₁ x) = e₂ x` for all `x ∈ V`. -/
def UnitaryGlobalizationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (V : Type w) [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ R.maximalCompact V)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V),
    R.IsGKModule ρ π → Langlands.Archimedean.IsAdmissibleGKModule ρ →
    IsFinitelyGeneratedGKModule ρ π →
    ∀ b : Langlands.InvariantPositiveForm ρ,
      (∀ (Y : R.lieAlgebra) (x y : V),
        b.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0) →
      (∃ (H : HilbertRepresentation.{v, w} G) (e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet),
        IsUnitaryGlobalization R ρ π b H e) ∧
      ∀ (H₁ H₂ : HilbertRepresentation.{v, w} G)
        (e₁ : V ≃ₗ[ℂ] harishChandraSpace R H₁.toFrechet)
        (e₂ : V ≃ₗ[ℂ] harishChandraSpace R H₂.toFrechet),
        IsUnitaryGlobalization R ρ π b H₁ e₁ → IsUnitaryGlobalization R ρ π b H₂ e₂ →
        ∃ U : H₁.Space ≃ₗᵢ[ℂ] H₂.Space,
          (∀ (g : G) (y : H₁.Space), U (H₁.action g y) = H₂.action g (U y)) ∧
          ∀ x : V, U ((e₁ x : H₁.toFrechet.Space) : H₁.Space) =
            ((e₂ x : H₂.toFrechet.Space) : H₂.Space)

end Langlands.RealReductive
