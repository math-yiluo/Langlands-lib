import Langlands.Representation.Finite.CharacterTrace
import Langlands.LinearAlgebra.PowerTraceEquality

/-! # Weighted trace sums for finite component actions -/

namespace Langlands.FiniteCharacter

universe w u t v

/-- Weighted sum of the twisted traces on the ambient spaces, before averaging. -/
noncomputable def twistedTraceSum {K : Type w} [Field K] {G : Type u} [Group G]
    {ι : Type t} [Fintype ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (c : ι → K) (ρ : ∀ i, Representation K G (V i))
    (F : ∀ i, V i ≃ₗ[K] V i) (n : ℕ) (g : G) : K :=
  ∑ i, c i * LinearMap.trace K (V i) (ρ i g⁻¹ * (F i).toLinearMap ^ n)

/-- Finite character averaging of weighted traces, including the alternating sum.
A character moved by the specific power has zero average at that power. -/
def CharacterTraceSumStatement : Prop :=
  ∀ (K : Type w) [Field K] [CharZero K] (G : Type u) [Group G] [Fintype G]
    (ι : Type t) [Fintype ι] (V : ι → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (c : ι → K) (ρ : ∀ i, Representation K G (V i)) (χ : G →* Kˣ)
    (σ : G ≃* G) (F : ∀ i, V i ≃ₗ[K] V i)
    (hF : ∀ i g v, F i (ρ i g v) = ρ i (σ g) (F i v)),
    (∀ (hχ : ∀ g, χ (σ g) = χ g) (n : ℕ),
      LinearAlgebra.powerTraceSum c (fun i => restrict (ρ i) χ σ (F i) hχ (hF i)) n =
        (∑ g, (χ g : K) * twistedTraceSum c ρ F n g) / (Nat.card G : K)) ∧
    (∀ n : ℕ, (∃ g, χ ((σ ^ n) g) ≠ χ g) →
      (∑ g, (χ g : K) * twistedTraceSum c ρ F n g) = 0)

end Langlands.FiniteCharacter
