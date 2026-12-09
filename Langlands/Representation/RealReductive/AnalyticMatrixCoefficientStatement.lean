import Langlands.Representation.RealReductive.HarishChandraModule
import Mathlib.Analysis.Analytic.Basic

/-!
# Analyticity and determination of `K`-finite matrix coefficients

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`, a
Fréchet representation `π` of `G` and a vector `v` of its Harish-Chandra space
`harishChandraSpace R π = V_K ∩ V^∞` whose span under the centre `Z(𝔤_ℂ)` of the enveloping
algebra is finite-dimensional, the proposition `AnalyticMatrixCoefficientStatement` asserts:

* (a) every coefficient `x ↦ λ(π(x) v)` with `λ` a continuous linear functional is real
  analytic, in the form: `Y ↦ λ(π(x · exp Y) v)` is real analytic at `0` in linear coordinates
  of `𝔤`, for every `x ∈ G`;
* (b) such coefficients are determined by the `(𝔤, K)`-module: if a linear map `T` from a
  `K`- and `𝔤`-stable subspace `X` of such vectors to the Harish-Chandra space of a second
  Fréchet representation `π'` intertwines the actions of `K` and the derivatives of `𝔤`, and
  `λ(π(k) w) = λ'(π'(k) T w)` for `k ∈ K` and `w ∈ X`, then `λ(π(x) w) = λ'(π'(x) T w)` for
  every `x ∈ G`.

This module states the proposition and does not prove it.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, 3.4.9, printed p. 85
(the `K`-finite vectors of a Hilbert representation on which the Casimir operator acts finitely
are analytic: the coefficient satisfies `p(Δ) f = 0` for the elliptic operator
`Δ = C − 2 C_K` and a monic polynomial `p`), and Theorem 3.4.11 with its proof, printed
pp. 85–86 (an infinitesimal equivalence intertwines the group actions, through the analyticity
of the coefficients and `G = K G⁰`). See the paired Markdown for the passage from Hilbert to
Fréchet carriers.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

section EnvelopingCenter

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- `v` is `Z(𝔤_ℂ)`-finite for the action `dπ` of `𝔤_ℂ = R.complexLieAlgebra`: the vectors
`dπ(z) v`, with `z` in the centre `R.envelopingCenter` of `U(𝔤_ℂ)` acting through
`UniversalEnvelopingAlgebra.lift`, span a finite-dimensional subspace. -/
def IsEnvelopingCenterFinite {W : Type w} [AddCommGroup W] [Module ℂ W]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (v : W) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
    UniversalEnvelopingAlgebra.lift ℂ dπ
      (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) v))

end EnvelopingCenter

/-- **Analyticity and determination of `K`-finite, `Z(𝔤_ℂ)`-finite matrix coefficients**
(Wallach 1988, 3.4.9, printed p. 85, and Theorem 3.4.11 with its proof, printed pp. 85–86).
Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group, `K = R.maximalCompact`,
`π` a Fréchet representation of `G`, and `(ρ, dπ)` its Harish-Chandra module on
`harishChandraSpace R π = V_K ∩ V^∞` (`IsHarishChandraModuleOf R π ρ dπ`).

(a) For every `v` in the Harish-Chandra space that is `Z(𝔤_ℂ)`-finite for `dπ`, every
continuous linear functional `ℓ`, every `x ∈ G` and every real-linear map `L : ℝ^d → 𝔤`, the
function `t ↦ ℓ(π(x · exp(L t)) v)` is real analytic at `0`.

(b) Let `π'` be a second Fréchet representation, `X` a subspace of the Harish-Chandra space of
`π` consisting of `Z(𝔤_ℂ)`-finite vectors and stable under `ρ(k)`, `k ∈ K`, and under
`dπ(1 ⊗ Y)`, `Y ∈ 𝔤`, and `T` a linear map to the Harish-Chandra space of `π'` with
`T(ρ(k) w) = π'(k) T w` and `T(dπ(1 ⊗ Y) w) = dπ'(Y) T w` (the derivative
`lieDerivativeFrechet R π' Y`) for `w ∈ X`. If continuous linear functionals `ℓ`, `ℓ'` satisfy
`ℓ(π(k) w) = ℓ'(π'(k) T w)` for all `k ∈ K` and `w ∈ X`, then `ℓ(π(x) w) = ℓ'(π'(x) T w)` for
all `x ∈ G` and `w ∈ X`. -/
def AnalyticMatrixCoefficientStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
    IsHarishChandraModuleOf R π ρ dπ →
      (∀ v : harishChandraSpace R π, IsEnvelopingCenterFinite R dπ v →
        ∀ (ℓ : π.Space →L[ℂ] ℂ) (x : G) (d : ℕ) (L : (Fin d → ℝ) →ₗ[ℝ] R.lieAlgebra),
          AnalyticAt ℝ (fun t : Fin d → ℝ => ℓ (π.action (x * R.exp (L t)) (v : π.Space))) 0) ∧
      ∀ (π' : FrechetRepresentation.{v, w'} G) (X : Submodule ℂ (harishChandraSpace R π))
        (T : harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R π')
        (ℓ : π.Space →L[ℂ] ℂ) (ℓ' : π'.Space →L[ℂ] ℂ),
        (∀ w ∈ X, IsEnvelopingCenterFinite R dπ w) →
        (∀ (k : R.maximalCompact), ∀ w ∈ X, ρ k w ∈ X) →
        (∀ (Y : R.lieAlgebra), ∀ w ∈ X, dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) w ∈ X) →
        (∀ (k : R.maximalCompact), ∀ w ∈ X,
          (T (ρ k w) : π'.Space) = π'.action (k : G) (T w)) →
        (∀ (Y : R.lieAlgebra), ∀ w ∈ X,
          (T (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) w) : π'.Space) = lieDerivativeFrechet R π' Y (T w)) →
        (∀ (k : R.maximalCompact), ∀ w ∈ X,
          ℓ (π.action (k : G) (w : π.Space)) = ℓ' (π'.action (k : G) (T w : π'.Space))) →
        ∀ (x : G), ∀ w ∈ X, ℓ (π.action x (w : π.Space)) = ℓ' (π'.action x (T w : π'.Space))

end Langlands.RealReductive
