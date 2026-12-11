import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement
import Langlands.Algebra.HarishChandra.SplitCartanVerma

/-! # Finitely many Verma parameters with a given central character

Given a Harish-Chandra isomorphism for a split Cartan subalgebra `𝔥`, a finite root reflection
group and the orbit description of the fibres of evaluation on the reflection-invariant
polynomials, a character of the enveloping center is the central character of only finitely many
Verma parameters `λ`. -/

set_option autoImplicit false

noncomputable section

universe v

namespace Langlands.Algebra.HarishChandra

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L}

/-- If `hc` is a Harish-Chandra isomorphism normalized as in
`HarishChandraIsomorphismStatement`, the root reflection group is finite, and two linear forms
agreeing on the reflection-invariant polynomials are conjugate under it, then for every character
`χ` of the enveloping center only finitely many `λ` satisfy `z ≡ χ z` modulo `R_Y(λ)` for all
central `z`. -/
theorem finite_vermaCentralFibre (hC : IsSplitCartan H) (B : WeightBasis H) {Y : H}
    (hY : IsRealRegular H Y)
    (hc : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) ≃ₐ[ℂ]
      reflectionInvariantSubalgebra H)
    (hhc : ∀ (Λ : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)),
      (z : UniversalEnvelopingAlgebra ℂ L) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L)
            (SymmetricAlgebra.lift Λ (hc z : SymmetricAlgebra ℂ H)) ∈
        vermaIdeal H Y (Λ + B.rho Y))
    [Finite (rootReflectionGroup H)]
    (horbit : ∀ Λ Λ' : H →ₗ[ℂ] ℂ,
      (∀ q ∈ reflectionInvariantSubalgebra H,
        SymmetricAlgebra.lift Λ q = SymmetricAlgebra.lift Λ' q) →
      ∃ s : rootReflectionGroup H, s.1 Λ = Λ')
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ) :
    {lam : H →ₗ[ℂ] ℂ | ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      (z : UniversalEnvelopingAlgebra ℂ L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (χ z) ∈ vermaIdeal H Y lam}.Finite := by
  set S := {lam : H →ₗ[ℂ] ℂ | ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      (z : UniversalEnvelopingAlgebra ℂ L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (χ z) ∈ vermaIdeal H Y lam} with hS
  rcases S.eq_empty_or_nonempty with h | ⟨lam₀, hlam₀⟩
  · rw [h]
    exact Set.finite_empty
  -- Every parameter in the fibre evaluates the invariant polynomials through `χ ∘ hc⁻¹`.
  have heval : ∀ lam ∈ S, ∀ (q) (hq : q ∈ reflectionInvariantSubalgebra H),
      SymmetricAlgebra.lift (lam - B.rho Y) q = χ (hc.symm ⟨q, hq⟩) := by
    intro lam hlam q hq
    have h₁ := hhc (lam - B.rho Y) (hc.symm ⟨q, hq⟩)
    rw [sub_add_cancel, AlgEquiv.apply_symm_apply] at h₁
    exact eq_of_sub_mem_vermaIdeal hC hY lam _ h₁ (hlam _)
  refine (Set.finite_range fun s : rootReflectionGroup H =>
    s.1 (lam₀ - B.rho Y) + B.rho Y).subset ?_
  intro lam hlam
  obtain ⟨s, hs⟩ := horbit (lam₀ - B.rho Y) (lam - B.rho Y) fun q hq => by
    rw [heval lam₀ hlam₀ q hq, heval lam hlam q hq]
  exact ⟨s, by simp only [hs, sub_add_cancel]⟩

end Langlands.Algebra.HarishChandra
