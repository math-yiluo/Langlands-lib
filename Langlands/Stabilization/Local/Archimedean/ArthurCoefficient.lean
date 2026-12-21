import Langlands.Stabilization.Local.Archimedean.ArthurProjection
import Langlands.LinearAlgebra.GMFamilies
import Mathlib.Algebra.Polynomial.Coeff

/-! # Arthur's constants `c^G_M(Y)`

Arthur, *The local behaviour of weighted orbital integrals* (1988), (12.5), p. 284, and
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.6,
printed pp. 992–993: for `Y ∈ U(𝔤)`,
`c^G_M(Y) = ∑_{P ∈ 𝓟(M)} ⟨μ_{P,d}(Y), ν⟩ ε^G_P(ν)`, `ε^G_P = θ_P⁻¹`, where `μ_{P,d}(Y)` is the
homogeneous component of degree `d = dim 𝔞_M − dim 𝔞_G` of Arthur's projection `μ_P(Y)` and `ν` is
a regular point of `𝔞^*_{M,ℂ}`; the value does not depend on `ν`. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

/-- The Lie algebra data of a Levi subgroup `M̃` of a real twisted group, relative to a split Cartan
subalgebra `𝔥` (the complexified Lie algebra of a maximal torus of `M̃`), in the conventions of
`Langlands.GMFamily`:

* `R` is a root set in a real inner product space `E` (in the application the restricted roots
  of `𝔞_{M̃₀}` for a minimal Levi subgroup `M̃₀ ⊆ M̃`) and `a ⊆ E` is a Levi space of `R`, the
  space `𝔞_{M̃}`, so that `Langlands.GMFamily.parabolics R a` is `𝓟(M̃)`;
* `ι : a → 𝔥` embeds `𝔞_{M̃}` as a totally real subspace of `𝔥`; on it every root of `𝔥` is the
  restriction of an element of `R` or zero, and every element of `R` nonzero on `a` restricts to
  `a` as a root of `𝔥`;
* `A = 𝔞_{M̃} ⊗ ℂ` is the complex span of `ι a`;
* `B` is an invariant bilinear form on `𝔤` whose restriction to `a` is the inner product, and
  `𝔪₁` is the orthogonal of `A` in the Levi subalgebra `𝔪` (the centralizer of `A`);
* `P₁ S = 𝔪₁ ⊕ 𝔲_S` and `V S = 𝔲_{S̄}` for a chamber `S` (the elements of `R` positive at a
  regular point of `a`), where `𝔲_S` is the sum of the root spaces of the roots of `𝔥` that agree
  on `a` with an element of `S`. -/
structure RealLeviDatum (L : Type v) [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- The root set. -/
  R : Finset E
  isRootSet : IsRootSet R
  /-- The space `𝔞_{M̃}`. -/
  a : Submodule ℝ E
  isLeviSpace : IsLeviSpace R a
  /-- The embedding of `𝔞_{M̃}` into `𝔥`. -/
  ι : a →ₗ[ℝ] H
  totallyReal : ∀ x y : a, ((ι x : H) : L) + Complex.I • ((ι y : H) : L) = 0 → x = 0 ∧ y = 0
  /-- On `a`, every root of `𝔥` is the restriction of an element of `R` or zero. -/
  root_restrict : ∀ χ : H → ℂ, weightSpace L χ ≠ ⊥ →
    ∃ r : E, (r = 0 ∨ r ∈ R) ∧ ∀ x : a, χ (ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)
  /-- Every element of `R` that is nonzero on `a` agrees on `a` with a root of `𝔥`. -/
  root_lift : ∀ r ∈ R, restrictedRoot a r ≠ 0 →
    ∃ χ : H → ℂ, weightSpace L χ ≠ ⊥ ∧ ∀ x : a, χ (ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)
  /-- The complexified split component `𝔞_{M̃} ⊗ ℂ`. -/
  A : LieSubalgebra ℂ L
  span_eq : Submodule.span ℂ (Set.range fun x : a => ((ι x : H) : L)) = A.toSubmodule
  /-- The invariant form. -/
  B : LinearMap.BilinForm ℂ L
  B_invariant : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆
  B_real : ∀ x y : a, B (ι x) (ι y) = ((⟪(x : E), (y : E)⟫ : ℝ) : ℂ)
  /-- The subalgebra `𝔪₁`. -/
  m₁ : LieSubalgebra ℂ L
  m₁_eq : (m₁ : Set L) =
    {X : L | (∀ z ∈ A, ⁅z, X⁆ = 0) ∧ ∀ x : a, B X ((ι x : H) : L) = 0}
  /-- The subalgebra `𝔭₁ = 𝔪₁ ⊕ 𝔲_S` of a chamber `S`. -/
  P₁ : Finset E → LieSubalgebra ℂ L
  P₁_eq : ∀ S ∈ parabolics R a, (P₁ S).toSubmodule = m₁.toSubmodule ⊔
    ⨆ (χ : H → ℂ) (_ : ∃ r ∈ S, ∀ x : a, χ (ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L χ : Submodule ℂ L)
  /-- The opposite nilradical `𝔲_{S̄}` of a chamber `S`. -/
  V : Finset E → LieSubalgebra ℂ L
  V_eq : ∀ S ∈ parabolics R a, (V S).toSubmodule =
    ⨆ (χ : H → ℂ) (_ : ∃ r ∈ S, ∀ x : a, χ (ι x) = -((⟪r, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L χ : Submodule ℂ L)

section Definitions

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem RealLeviDatum.ι_mem_A (D : RealLeviDatum L H E) (x : D.a) :
    ((D.ι x : H) : L) ∈ D.A := by
  rw [← LieSubalgebra.mem_toSubmodule, ← D.span_eq]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- `d = dim 𝔞_{M̃} − dim 𝔞_{G̃}`, with `𝔞_{G̃}` the common kernel of the roots. -/
def RealLeviDatum.codim (D : RealLeviDatum L H E) : ℕ :=
  Module.finrank ℝ D.a - Module.finrank ℝ (centralSpace D.R)

/-- `θ_P(ν) = vol(𝔞_M^G / ℤ(Δ_P^∨))⁻¹ ∏_{α ∈ Δ_P} ν(α^∨)` at a point `ν ∈ 𝔞^*_{M,ℂ}`, given as a
`ℂ`-linear form on `A`, with the coroots replaced by the positive multiples `simpleRoots a S` of
them, as in `Langlands.GMFamily.theta`. -/
def RealLeviDatum.theta (D : RealLeviDatum L H E) (S : Finset E) (ν : D.A →ₗ[ℂ] ℂ) : ℂ :=
  ((gramVolume fun v : simpleRoots D.a S => ((v : D.a) : E) : ℝ) : ℂ)⁻¹ *
    ∏ v : simpleRoots D.a S, ν ⟨((D.ι (v : D.a) : H) : L), D.ι_mem_A (v : D.a)⟩

/-- The value at `ν` of the homogeneous component of degree `d` of `s ∈ Sym(𝔞)`: the coefficient
of `tᵈ` in `s(tν)`. -/
def homogeneousEvaluation {A : LieSubalgebra ℂ L} (d : ℕ) (ν : A →ₗ[ℂ] ℂ)
    (s : SymmetricAlgebra ℂ A) : ℂ :=
  (SymmetricAlgebra.lift (ν.smulRight (Polynomial.X : Polynomial ℂ)) s).coeff d

/-- Arthur's constant `c^G_M(Y) = ∑_{P ∈ 𝓟(M)} ⟨μ_{P,d}(Y), ν⟩ θ_P(ν)⁻¹` at the point `ν`. -/
def RealLeviDatum.arthurConstant (D : RealLeviDatum L H E) (ν : D.A →ₗ[ℂ] ℂ)
    (Y : UniversalEnvelopingAlgebra ℂ L) : ℂ :=
  ∑ S ∈ parabolics D.R D.a,
    homogeneousEvaluation D.codim ν (arthurProjection (D.P₁ S) D.A (D.V S) Y) *
      (D.theta S ν)⁻¹

end Definitions

/-- Mœglin–Waldspurger IX.1.6, printed p. 993 ("L'expression ci-dessus ne dépend pas de `ν`"),
and Arthur 1988, p. 284: for a finite-dimensional complex Lie algebra with split Cartan subalgebra
`𝔥` and Levi data `D`, the constant `c^G_M(Y)` takes the same value at all points `ν` where every
`θ_P(ν)` is nonzero, for every `Y ∈ U(𝔤)`. -/
def ArthurConstantIndependenceStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (D : RealLeviDatum L H E) (ν ν' : D.A →ₗ[ℂ] ℂ),
      (∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0) →
      (∀ S ∈ parabolics D.R D.a, D.theta S ν' ≠ 0) →
      ∀ Y : UniversalEnvelopingAlgebra ℂ L, D.arthurConstant ν Y = D.arthurConstant ν' Y

end Langlands.Stabilization.Local.Archimedean
