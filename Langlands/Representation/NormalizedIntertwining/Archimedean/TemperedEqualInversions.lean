import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictEqualReduction

/-! # Injectivity on equal real inversion differences -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The parameters whose real differences vanish at every inversion of `σ`. -/
def equalInversionCone {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℂ) :=
  {s | ∀ ij ∈ permutationInversions m σ, (s ij.1 - s ij.2).re = 0}

/-- Inverse transport of both indices reverses the order of an inverted pair. -/
theorem mem_equalInversionCone_inv {m : ℕ} {σ : Equiv.Perm (Fin m)} {s : Fin m → ℂ}
    (hs : s ∈ equalInversionCone σ) :
    (fun i => s (σ⁻¹ i)) ∈ equalInversionCone σ⁻¹ := by
  intro ij hij
  obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  have h : (σ⁻¹ ij.2, σ⁻¹ ij.1) ∈ permutationInversions m σ := by
    apply (mem_permutationInversions_iff _ _ _).mpr
    refine ⟨hinv, ?_⟩
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hlt
  have he := hs _ h
  change (s (σ⁻¹ ij.1) - s (σ⁻¹ ij.2)).re = 0
  simp only [Complex.sub_re] at he ⊢
  linarith

/-- Regularity on the closed inversion cone and the cocycle give injectivity at
parameters with zero real part on every inverted difference. -/
theorem temperedInjectivityOnEqualInversions_of_cocycle
    (hcoc : NormalizedCocycleFor F S) (hhol : TemperedHolomorphyOnClosedCone S) :
    TemperedInjectivityOnEqualInversions S := by
  intro a N B π hπ σ s hs A hA
  have hπ' (i : Fin (permutedShape B σ).length) :=
    hπ (σ⁻¹ i)
  have hs' : ∀ ij ∈ permutationInversions (permutedShape B σ).length σ⁻¹,
      0 ≤ (permutedParameter σ s ij.1 - permutedParameter σ s ij.2).re :=
    fun ij hij => (mem_equalInversionCone_inv (σ := σ) (s := s) hs ij hij).ge
  obtain ⟨Q, hQ, hQs⟩ :=
    hhol a N (permutedShape B σ) (permutedBlocks σ π) hπ' σ⁻¹ (permutedParameter σ s) hs'
  have hD : IsNormalizedValue S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s) (Q.value (permutedParameter σ s)) :=
    ⟨Q, hQ, hQs, rfl⟩
  have hidentity (ω : Equiv.Perm (Fin B.length)) (hω : ω = 1) :
      ∃ E, IsNormalizedValue S a ω π s E ∧ Function.Injective E.1 := by
    subst ω
    obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun i => (hπ i).2)
    obtain ⟨P, hP, hPs⟩ := normalizedHolomorphicAt_one S a π s hds.1
    have hPval : IsNormalizedValue S a 1 π s (P.value s) := ⟨P, hP, hPs, rfl⟩
    refine ⟨P.value s, hPval, ?_⟩
    rw [normalizedValue_one S a hPval]
    exact fun _ _ h => h
  obtain ⟨E, hE, hEinj⟩ := hidentity (σ⁻¹ * σ) (inv_mul_cancel σ)
  have hcomp := normalizedValue_comp hcoc (fun i => (hπ i).1) σ σ⁻¹ s hA hD hE
  intro f g hfg
  apply hEinj
  rw [hcomp]
  exact congrArg (Q.value (permutedParameter σ s)).1 hfg

end Langlands.NormalizedIntertwining.Archimedean
