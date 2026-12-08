import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness

/-! # Transfer of an unnormalized presentation through an embedding -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B C : BlockShape N}

/-- If the values of a fine presentation on a slice agree with the coarse integral through
the embeddings on a coarse convergence chamber, that integral has a presentation with the
pulled-back denominator. The numerator square holds on the entire parameter space. -/
theorem exists_unnormalizedPresentation_of_embedding
    (μ : AdditiveHaarMeasure F) (τ : Equiv.Perm (Fin B.length)) (σ : Equiv.Perm (Fin C.length))
    (π : Blocks F B) (ρ : Blocks F C) (φ : (Fin B.length → ℂ) → Fin C.length → ℂ)
    (hφ : Differentiable ℂ φ)
    (P : MeromorphicFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ ρ) i).gkRep)
    (E₁ : ∀ t, InducedMap π t ρ (φ t))
    (E₂ : ∀ t, InducedMap (permutedBlocks τ π) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (φ t)))
    (e₁ : CompactChart F B →ₗ[ℂ] CompactChart F C)
    (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ))
    (hE₁ : ∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f))
    (hE₂ : ∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f))
    (hi : ∀ t, Function.Injective (E₂ t).1)
    (h : ∃ c : ℝ, ∀ t : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length τ, c < (t ij.1 - t ij.2).re) →
      P.IsRegularAt (φ t) ∧ ∃ A, IsIntertwiningIntegral μ τ π t A ∧
        ∀ f, (E₂ t).1 (A.1 f) = (P.value (φ t)).1 ((E₁ t).1 f)) :
    ∃ U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsUnnormalizedPresentation μ τ π U ∧ (∀ t, U.den t = P.den (φ t)) ∧
      ∀ t f, (E₂ t).1 ((U.num t).1 f) = (P.num (φ t)).1 ((E₁ t).1 f) := by
  obtain ⟨c, hc⟩ := h
  let V : Set (Fin B.length → ℂ) :=
    {t | ∀ ij ∈ permutationInversions B.length τ, c < (t ij.1 - t ij.2).re}
  have hne : V.Nonempty := exists_inversionChamber τ c
  have hp : ∃ t, P.den (φ t) ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, (hc t ht).1⟩
  let R := (P.pullback φ hφ hp).precompose_chart E₁ e₁ hE₁
  have hrange (t : Fin B.length → ℂ) (ht : t ∈ V) :
      LinearMap.range (R.num t).1 ≤ LinearMap.range (E₂ t).1 := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨hreg, A, _, hA⟩ := hc t ht
    refine ⟨P.den (φ t) • A.1 f, ?_⟩
    rw [map_smul, hA f]
    change P.den (φ t) • ((P.den (φ t))⁻¹ • (P.num (φ t)).1 ((E₁ t).1 f)) = _
    rw [smul_smul, mul_inv_cancel₀ hreg, one_smul]
    rfl
  obtain ⟨U, hden, hnum⟩ := R.exists_factorThrough_embedding hadm E₂ e₂ hE₂ hi
    (isOpen_inversionChamber τ c) hne hrange
  have hUden (t : Fin B.length → ℂ) : U.den t = P.den (φ t) := congrFun hden t
  refine ⟨U, ⟨c, ?_⟩, hUden, hnum⟩
  intro t ht
  obtain ⟨hreg, A, hA, hcomp⟩ := hc t ht
  have hv : U.value t = A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply hi t
    change (E₂ t).1 ((U.den t)⁻¹ • (U.num t).1 f) = (E₂ t).1 (A.1 f)
    rw [map_smul, hUden, hnum]
    exact (hcomp f).symm
  constructor
  · change U.den t ≠ 0
    rw [hUden]
    exact hreg
  · rw [hv]
    exact hA

end Langlands.NormalizedIntertwining.Archimedean
