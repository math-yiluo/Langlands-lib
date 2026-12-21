import Langlands.Stabilization.Local.Archimedean.HarishChandraMap
import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Coefficients of Harish-Chandra's map along a twisted torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.5,
Lemma, printed pp. 989–992. Writing `V = ∑ a_{k,l}(σ, V) Γ_σ(Y_k ⊗ H_l)` for the regular twists
`σ = Ad(t) ∘ σ₀` of a split Cartan subalgebra, the coefficients are Laurent polynomials in the
root values of `t` divided by a power of `D_⋆(σ)`, and the coefficients with `k ≠ 0` of an
element commuting with the `σ`-fixed part of `𝔥` tend to zero when `t` tends to infinity along
a positive system. -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct Filter

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v w

section Definitions

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- `τ` acts on each weight space `𝔤_χ` of `𝔥` by the scalar `exp χ(X)`: it is the adjoint
action of `exp X` in the torus with Lie algebra `𝔥`. -/
def IsWeightExponential (X : H) (τ : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  ∀ (χ : H → ℂ) (x : L), x ∈ weightSpace L χ → τ x = Complex.exp (χ X) • x

/-- The coefficients `a` express `V` through `Γ_σ` in the bases `Y` of `Sym(𝔮)` and `B` of
`Sym(𝔥)`: `V = ∑_{k,l} a(k,l) Γ_σ(Y_k ⊗ B_l)`, the expansion IX.1.5 (2). -/
def IsHarishChandraExpansion {ιY ιB : Type w} (σ : L →ₗ[ℂ] L)
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (V : U) (a : ιY × ιB →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ (fun p : ιY × ιB => symmetricHarishChandraMap H σ (Y p.1 ⊗ₜ B p.2))
    a = V

/-- The roots: the nonzero weights of `𝔥` with a nonzero weight space. -/
def cartanRoots : Set (H → ℂ) :=
  {χ | χ ≠ 0 ∧ weightSpace L χ ≠ ⊥}

end Definitions

/-- A basis of the symmetric tensors normalized as in IX.1.5: `Y_{k₀} = 1` and every other basis
vector has constant term zero. -/
def IsUnitNormalized {M : Type v} [AddCommGroup M] [Module ℂ M] {ιY : Type w}
    (Y : Module.Basis ιY ℂ (symmetricTensors M)) (k₀ : ιY) : Prop :=
  ((Y k₀ : symmetricTensors M) : TensorAlgebra ℂ M) = 1 ∧
    ∀ k, k ≠ k₀ → TensorAlgebra.algebraMapInv ((Y k : symmetricTensors M) : TensorAlgebra ℂ M) = 0

/-- Mœglin–Waldspurger IX.1.5, Lemma (i), printed p. 989: the coefficients of Harish-Chandra's
map are rational along the twisted torus. Let `σ₀` normalize the split Cartan subalgebra `𝔥`,
and for `X ∈ 𝔥` let `τ X` be the adjoint action of `exp X`, so that `σ_X = τ X ∘ σ₀` runs over
the adjoint actions of the twisted torus. For all bases `Y`, `B`, all `V` and all `(k, l)` there
are `n` and finitely many coefficients `c_μ`, indexed by elements `μ` of the root lattice, with
`D_⋆(σ_X)ⁿ a_{k,l}(σ_X, V) = ∑_μ c_μ exp μ(X)` for every `X` with `σ_X` regular. -/
def HarishChandraCoefficientsRationalStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ σ₀ : L ≃ₗ⁅ℂ⁆ L, (∀ h : L, h ∈ H → σ₀ h ∈ H) →
    ∀ τ : H → L ≃ₗ⁅ℂ⁆ L, (∀ X : H, IsWeightExponential H X (τ X)) →
    ∀ {ιY ιB : Type v} (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
      (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (V : UniversalEnvelopingAlgebra ℂ L)
      (k : ιY) (l : ιB),
      ∃ (n : ℕ) (c : (H → ℂ) →₀ ℂ),
        (∀ μ ∈ c.support, μ ∈ AddSubgroup.closure (cartanRoots H)) ∧
        ∀ X : H, IsRegularTwist H (σ₀.trans (τ X)) →
          ∀ a : ιY × ιB →₀ ℂ,
            IsHarishChandraExpansion H (σ₀.trans (τ X)).toLieHom.toLinearMap Y B V a →
            starDiscriminant H (σ₀.trans (τ X)).toLieHom.toLinearMap ^ n * a (k, l) =
              c.sum fun μ cμ => cμ * Complex.exp (μ X)

/-- Mœglin–Waldspurger IX.1.5, Lemma (ii), printed p. 989: decay of the coefficients along the
twisted torus. Let `σ` normalize the split Cartan subalgebra `𝔥`, let `X₀ ∈ 𝔥` be real-regular
(it fixes the positive roots `Re χ(X₀) > 0`), and let `Xⱼ ∈ 𝔥` be fixed by `σ` with
`Re χ(Xⱼ) → ∞` for every positive root `χ`; let `τ j` be the adjoint action of `exp Xⱼ` and
suppose every `σⱼ = τ j ∘ σ` regular. If `V ∈ U(𝔤)` commutes with the `σ`-fixed vectors of `𝔥`
and `Y` is a basis of `Sym(𝔮)` with `Y_{k₀} = 1` and the other vectors of constant term zero,
then for `k ≠ k₀` and every `l` the coefficients `a_{k,l}(σⱼ, V)` tend to zero. -/
def HarishChandraCoefficientsLimitStatement : Prop :=
  ∀ (L : Type v) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), Langlands.Algebra.HarishChandra.IsSplitCartan H →
    ∀ σ : L ≃ₗ⁅ℂ⁆ L, (∀ h : L, h ∈ H → σ h ∈ H) →
    ∀ X₀ : H, Langlands.Algebra.HarishChandra.IsRealRegular H X₀ →
    ∀ X : ℕ → H, (∀ j, σ (X j : L) = X j) →
    (∀ χ ∈ cartanRoots H, 0 < (χ X₀).re → Tendsto (fun j => (χ (X j)).re) atTop atTop) →
    ∀ τ : ℕ → L ≃ₗ⁅ℂ⁆ L, (∀ j, IsWeightExponential H (X j) (τ j)) →
    (∀ j, IsRegularTwist H (σ.trans (τ j))) →
    ∀ V : UniversalEnvelopingAlgebra ℂ L,
      (∀ Z : H, σ (Z : L) = Z → Commute (UniversalEnvelopingAlgebra.ι ℂ (Z : L)) V) →
    ∀ {ιY ιB : Type v} (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
      (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (k₀ : ιY), IsUnitNormalized Y k₀ →
    ∀ a : ℕ → ιY × ιB →₀ ℂ,
      (∀ j, IsHarishChandraExpansion H (σ.trans (τ j)).toLieHom.toLinearMap Y B V (a j)) →
      ∀ k, k ≠ k₀ → ∀ l : ιB, Tendsto (fun j => a j (k, l)) atTop (nhds 0)

/-- Mœglin–Waldspurger IX.1.5, Lemma, printed p. 989: both parts (i) and (ii). -/
def HarishChandraCoefficientsStatement : Prop :=
  HarishChandraCoefficientsRationalStatement.{v} ∧ HarishChandraCoefficientsLimitStatement.{v}

end Langlands.Stabilization.Local.Archimedean
