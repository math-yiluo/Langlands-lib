import Langlands.Stabilization.Local.WeightedReal.CutoffQuotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

/-! # The rational constant term of MW IX.5.3

We assemble compact Paley–Wiener inverses for height cutoffs of the rational weighted characters
into one continuous map on almost compact tests. Haar measures are fixed. -/

noncomputable section

open Langlands.Analysis Langlands.Stabilization.Local.WeightedReal Classical
open scoped ContDiff Manifold

namespace Langlands.Stabilization.Local.Archimedean

universe v w x y z u t

section

variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
  (A : Type x) [NormedAddCommGroup A] [NormedSpace ℝ A]
  (H : M → A) (N : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) M))

/-- Finite translates in the space of almost compact tests. Use `r` indexed by a product
of two compact groups to take both left and right translates. -/
def finiteAlmostCompact {K : Type y} (r : K → M → M) : Submodule ℂ (almostCompact E A H) where
  carrier := {f | ∃ W : Submodule ℂ (M → ℂ), W.FG ∧ ∀ k, (fun m => f.val (r k m)) ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  add_mem' := by
    rintro f g ⟨U, hU, hf⟩ ⟨V, hV, hg⟩
    exact ⟨U ⊔ V, hU.sup hV, fun k => Submodule.add_mem_sup (hf k) (hg k)⟩
  smul_mem' := by
    rintro c f ⟨U, hU, hf⟩
    exact ⟨U, hU, fun k => U.smul_mem c (hf k)⟩

/-- Invariant classes of almost compact tests, presented by all compact height cutoffs
modulo the common kernel of the regular orbital integrals. -/
abbrev heightQuotient := almostCompact E A H ⧸ almostCompactKernel E A H N

/-- The image of the finite tests in the invariant quotient. -/
def finiteHeightQuotient {K : Type y} (r : K → M → M) : Submodule ℂ (heightQuotient E A H N) :=
  (finiteAlmostCompact E A H r).map (almostCompactKernel E A H N).mkQ

/-- Height coefficient of an invariant class, evaluated after a cutoff equal to one at `X`.
`I` is the compact spectral pairing for the chosen tempered distribution. -/
def heightPair (e : A → ManifoldTestFunction 𝓘(ℝ, A) A)
    (I : A → (ManifoldTestFunction 𝓘(ℝ, E) M ⧸ N) →ₗ[ℂ] ℂ) (X : A) :
    heightQuotient E A H N →ₗ[ℂ] ℂ :=
  (I X).comp ((LinearMap.proj (e X)).comp (quotientCutoffs E A H N))

/-- Assemble the compact inverse transforms `L b` into an almost compact class by a linear
left inverse to the cutoff embedding. Values of the left inverse outside its range do not
enter under the compatibility hypotheses. The fallback for a noninjective cutoff map is zero. -/
def rationalPhi {C : Type z} [AddCommGroup C] [Module ℂ C]
    (L : ManifoldTestFunction 𝓘(ℝ, A) A → C →ₗ[ℂ] (ManifoldTestFunction 𝓘(ℝ, E) M ⧸ N)) :
    C →ₗ[ℂ] heightQuotient E A H N :=
  let q := quotientCutoffs E A H N
  if h : LinearMap.ker q = ⊥ then
    (q.exists_leftInverse_of_injective h).choose.comp (LinearMap.pi L)
  else 0

end

/-- MW IX.5.3 under compact spectral separation, cutoff covariance, continuous compact
Paley–Wiener inversion, and the finite type support criteria for the two spaces. -/
def RationalPhiStatement : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type w) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : Type x) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (H : M → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ H)
    (N : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) M))
    (hN : ∀ b, N ≤ N.comap (multiplyByCutoff E A hH b)),
    letI := testTopology E M
    letI := almostCompactTopology E A H
    let cut := fun b => N.mapQ N (multiplyByCutoff E A hH b) (hN b)
    let Q := heightQuotient E A H N
    let Qc := ManifoldTestFunction 𝓘(ℝ, E) M ⧸ N
    IsClosed (N : Set (ManifoldTestFunction 𝓘(ℝ, E) M)) →
    ∀ {P : Type u} {C : Type z} [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
      (e : A → ManifoldTestFunction 𝓘(ℝ, A) A) (I : P → A → Qc →ₗ[ℂ] ℂ)
      (J : P → A → C →ₗ[ℂ] ℂ) (L : ManifoldTestFunction 𝓘(ℝ, A) A → C →ₗ[ℂ] Qc),
      (∀ X, (e X).val X = 1) →
      (∀ a d : Qc, (∀ π X, I π X a = I π X d) → a = d) →
      (∀ π X b a, I π X (cut b a) = b.val X * I π X a) →
      (∀ b, Continuous (L b)) → (∀ b π X f, I π X (L b f) = b.val X * J π X f) →
      let Φ := rationalPhi E A H N L
      let read := fun π => heightPair E A H N e (I π)
      (∀ f b, quotientCutoffs E A H N (Φ f) b = L b f) ∧ Continuous Φ ∧
      (∀ π X f, read π X (Φ f) = J π X f) ∧
      (∀ Ψ : C →ₗ[ℂ] Q, (∀ π X f, read π X (Ψ f) = J π X f) → Ψ = Φ) ∧
      ∀ {K : Type y} (r : K → M → M) (S : Submodule ℂ C) {τ : Type t}
        (occurs : τ → P → Prop) (D : Set P),
        (∀ f ∈ S, ∃ T : Finset τ, ∀ π ∈ D, (∀ i ∈ T, ¬ occurs i π) → ∀ X, J π X f = 0) →
        (∀ a : Q, ∀ T : Finset τ, (∀ π ∈ D, (∀ i ∈ T, ¬ occurs i π) → ∀ X, read π X a = 0) →
          a ∈ finiteHeightQuotient E A H N r) →
        S ≤ (finiteHeightQuotient E A H N r).comap Φ

end Langlands.Stabilization.Local.Archimedean
