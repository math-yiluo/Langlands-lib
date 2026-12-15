import Langlands.Global.Adelic
import Langlands.Global.CompletionPadic
import Mathlib.Data.Nat.PrimeFin

/-! # Finite exclusions for the weighted fundamental lemma -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Langlands.Global Langlands.Global.CompletionPadic

universe u

/-- Full degree over the rational p-adic field via the canonical completion map. -/
abbrev completionDegree {k : Type u} [Field k] [NumberField k] (v : FinitePlace k) : ℕ :=
  letI := padicAlgebra v
  Module.finrank (Padic (residuePrime v)) (v.adicCompletion k)

/-- The absolute local degree is bounded by the absolute global degree. -/
def LocalDegreeBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (v : FinitePlace k),
    completionDegree v ≤ Module.finrank ℚ k

/-- The image of the rational scale is a unit of the completed integers. -/
def IsScaleUnit {k : Type u} [Field k] [NumberField k] (v : FinitePlace k) (b : ℚ) : Prop :=
  ∃ x : (v.adicCompletionIntegers k)ˣ,
    (x.val : v.adicCompletion k) = algebraMap ℚ (v.adicCompletion k) b

/-- A common sufficient cutoff, with supremum zero for an empty family. -/
def primeCutoff (k : Type u) [Field k] [NumberField k] (N : Finset ℕ) (B : ℕ) : ℕ :=
  max B (max 5 (N.sup id * Module.finrank ℚ k + 1))

/-- Small rational primes together with the prime support of all scales. -/
def excludedPrimes (k : Type u) [Field k] [NumberField k] (N : Finset ℕ)
    (scales : Finset ℚ) (B : ℕ) : Finset ℕ :=
  ((Finset.range (primeCutoff k N B + 1)).filter Nat.Prime) ∪
    scales.biUnion (fun b => b.num.natAbs.primeFactors ∪ b.den.primeFactors)

/-- One enlargement works for every supplied bound and scale simultaneously. -/
def UniformFiniteExceptionStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (S₀ : Finset (FinitePlace k))
    (N : Finset ℕ) (scales : Finset ℚ) (B : ℕ), 0 ∉ scales →
    ∃ S : Finset (FinitePlace k), S₀ ⊆ S ∧
      (∀ v, v ∈ S ↔ v ∈ S₀ ∨ residuePrime v ∈ excludedPrimes k N scales B) ∧
      ∀ v : FinitePlace k, v ∉ S →
        B < residuePrime v ∧ 5 < residuePrime v ∧
        (∀ n ∈ N, n * completionDegree v + 1 < residuePrime v) ∧
        ∀ b ∈ scales, IsScaleUnit v b

/-- Over ℚ the bound 3 and the scale 2 exclude precisely the primes 2, 3 and 5. -/
theorem rationalExcludedPrimes :
    excludedPrimes ℚ {3} {2} 5 = {2, 3, 5} := by
  unfold excludedPrimes primeCutoff
  rw [Module.finrank_self, Finset.sup_singleton]
  rw [Finset.singleton_biUnion]
  change (Finset.range 6).filter Nat.Prime ∪ (Nat.primeFactors 2 ∪ Nat.primeFactors 1) = _
  rw [Nat.prime_two.primeFactors, Nat.primeFactors_one]
  decide

/-- Specialization of the uniform assertion to ℚ with bound 3 and scale 2. -/
theorem rationalScaleTwo (h : UniformFiniteExceptionStatement.{0}) :
    ∃ S : Finset (FinitePlace ℚ),
      (∀ v, v ∈ S ↔ residuePrime v ∈ ({2, 3, 5} : Finset ℕ)) ∧
      ∀ v : FinitePlace ℚ, v ∉ S →
        5 < residuePrime v ∧ 3 * completionDegree v + 1 < residuePrime v ∧ IsScaleUnit v 2 := by
  obtain ⟨S, _, hS, hgood⟩ := h ℚ ∅ {3} {2} 5 (by decide)
  refine ⟨S, fun v => ?_, fun v hv => ?_⟩
  · simpa only [Finset.notMem_empty, false_or, rationalExcludedPrimes] using hS v
  · obtain ⟨_, hp, hdeg, hu⟩ := hgood v hv
    exact ⟨hp, hdeg 3 (Finset.mem_singleton_self _), hu 2 (Finset.mem_singleton_self _)⟩

end Langlands.Endoscopy.Weighted
