import Langlands.Global.AdelicExponentPolynomialIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Pointwise limits of polynomial exponential functions

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011), §4,
pp.315–316: polynomial exponential functions `v ↦ ∑ₖ Pₖ(v) e^{λₖ(v)}` on a real vector space with
at most `l` exponents counted with multiplicity `deg Pₖ + 1`, all in a set `A`, and Lemma 1: for
compact `A` this class is closed under pointwise limits on a nonempty open set.

* `IsPolyExpWithin A l f`: `f ∈ PE_{≤ l}(A)`.
* `IsPolyExpWithin.mono_exponents`, `IsPolyExpWithin.comp_linear`: enlarging the exponent set and
  pulling back along a linear map.
* `PolynomialExponentialLimitStatement`: Lapid's Lemma 1. -/

noncomputable section

open Filter Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Lapid 2011, §4, p.316: `PE_{≤ l}(A)`.** A function `f` on a real vector space `V` is a
polynomial exponential with at most `l` exponents in `A ⊆ V^*_ℂ = Hom_ℝ(V, ℂ)` when
`f(v) = ∑_{k < m} P_k(v) e^{λ_k(v)}` with every `λ_k ∈ A`, every `P_k` a complex polynomial
function of degree at most `d_k` (`Langlands.Global.polynomialFunctions`), and
`∑_k (d_k + 1) ≤ l`. -/
def IsPolyExpWithin (A : Set (V →ₗ[ℝ] ℂ)) (l : ℕ) (f : V → ℂ) : Prop :=
  ∃ (m : ℕ) (lam : Fin m → V →ₗ[ℝ] ℂ) (d : Fin m → ℕ) (P : Fin m → V → ℂ),
    (∀ k, lam k ∈ A) ∧ (∀ k, P k ∈ Langlands.Global.polynomialFunctions V (d k)) ∧
    ∑ k, (d k + 1) ≤ l ∧ ∀ v, f v = ∑ k, P k v * Complex.exp (lam k v)

/-- Enlarging the set of allowed exponents preserves `PE_{≤ l}`. -/
theorem IsPolyExpWithin.mono_exponents {A B : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hAB : A ⊆ B) : IsPolyExpWithin B l f := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  exact ⟨m, lam, d, P, fun k => hAB (hlam k), hP, hd, hfv⟩

/-- Pulling back along a real-linear map `L : W → V` maps `PE_{≤ l}(A)` on `V` into
`PE_{≤ l}(L^* A)` on `W`, where `L^* λ = λ ∘ L`. -/
theorem IsPolyExpWithin.comp_linear {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ} (hf : IsPolyExpWithin A l f) (L : W →ₗ[ℝ] V) :
    IsPolyExpWithin ((fun lam : V →ₗ[ℝ] ℂ => lam.comp L) '' A) l (f ∘ L) := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  exact ⟨m, fun k => (lam k).comp L, d, fun k => P k ∘ L, fun k => ⟨lam k, hlam k, rfl⟩,
    fun k => Langlands.Global.polynomialFunctions_comp_linear L (hP k), hd,
    fun w => hfv (L w)⟩

/-- **Lapid 2011, Lemma 1 (p.316).** Let `E` be a finite-dimensional real normed space, `A` a set
of real-linear maps `E → ℂ` that is compact (for the topology of `E →L[ℝ] ℂ`, transported by
`LinearMap.toContinuousLinearMap`), and `l` a natural number. If a sequence `fₙ ∈ PE_{≤ l}(A)`
converges pointwise on a nonempty open set `U ⊆ E` to a function `g`, then `fₙ` converges
pointwise on all of `E` to a function `G ∈ PE_{≤ l}(A)`, and `G = g` on `U`. -/
def PolynomialExponentialLimitStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Set (E →ₗ[ℝ] ℂ)), IsCompact (LinearMap.toContinuousLinearMap '' A) →
  ∀ (l : ℕ) (f : ℕ → E → ℂ), (∀ n, IsPolyExpWithin A l (f n)) →
  ∀ U : Set E, IsOpen U → U.Nonempty → ∀ g : E → ℂ,
    (∀ v ∈ U, Tendsto (fun n => f n v) atTop (𝓝 (g v))) →
    ∃ G : E → ℂ, IsPolyExpWithin A l G ∧
      (∀ v, Tendsto (fun n => f n v) atTop (𝓝 (G v))) ∧ ∀ v ∈ U, g v = G v

end Langlands.Analysis
