import Langlands.Representation.RealReductive.ComplexRegularUnitaryTempered
import Langlands.Representation.RealReductive.ComplexRegularUnitaryPrincipalSeriesStatement
import Langlands.Representation.Archimedean.ComplexStandardPermutationProof

/-!
# Proof of `ComplexRegularUnitaryPrincipalSeriesStatement`

`Langlands.RealReductive.complexRegularUnitaryPrincipalSeries n` proves
`ComplexRegularUnitaryPrincipalSeriesStatement n`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean Langlands.RealReductive.Dirac
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open ComplexGroupGK

/-- **The regular unitary representations of `GL_n(ℂ)` are unitary principal series.** -/
theorem complexRegularUnitaryPrincipalSeries (n : ℕ) :
    ComplexRegularUnitaryPrincipalSeriesStatement n := by
  intro κ hκ P hP
  obtain ⟨d, σ, hexp, hwt, A, hAbij, hA⟩ := exists_tempered_model κ hκ P hP
  set χ : Fin n → ComplexCharacterData := fun i =>
    characterOfParams (2 * baseChangeWeight κ false i + (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) 0
    with hχ
  refine ⟨χ, fun i => characterOfParams_exponent _ _, fun i => characterOfParams_weight _ _, ?_⟩
  intro ds
  have hdχ : ∀ a, d a = χ (σ a) := by
    intro a
    apply ComplexPermutation.eq_of_params
    · rw [hχ, characterOfParams_weight]
      have h : ((d a).weight : ℝ) = ((2 * baseChangeWeight κ false (σ a) + (n : ℤ) - 1 -
          2 * (((σ a : Fin n) : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [hwt a]
        simp only [regularWeight, glRho, baseChangeWeight, Bool.false_eq_true, ite_false]
        push_cast
        ring
      exact_mod_cast h
    · rw [hexp a, hχ, characterOfParams_exponent]
  have hperm : (List.ofFn χ).Perm (List.ofFn d) := by
    rw [show d = χ ∘ σ from funext hdχ]
    exact (σ.ofFn_comp_perm χ).symm
  have hirrd : IsIrreducibleGKModule (complexStandardRep n (List.ofFn d))
      (complexStandardLie n (List.ofFn d)) := by
    refine complexTemperedStandardIrreducible n (List.ofFn d) List.length_ofFn ?_
    intro d₁ h₁ d₂ h₂
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h₁
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h₂
    rw [hexp i, hexp j]
  obtain ⟨T, hTbij, hT⟩ :=
    complexStandardPermutation n (List.ofFn d) (List.ofFn χ) List.length_ofFn hperm hirrd
  refine ⟨LinearEquiv.ofBijective (A ∘ₗ T) (hAbij.comp hTbij), fun k g hkg x => ?_,
    fun X x => ?_⟩
  · change ((A (T (complexStandardRep n (List.ofFn χ) k x)) : P.Space)) =
      P.action g (A (T x) : P.Space)
    rw [hT.map_rep, hA.map_rep, kRep_apply_coe]
    have hg : unitaryUnit k = g := Units.ext (funext fun u => by cases u; exact hkg)
    rw [hg]
  · change A (T (complexStandardLie n (List.ofFn χ) ((1 : ℂ) ⊗ₜ[ℝ] X ()) x)) =
      P.lie (complexification X) (A (T x))
    rw [hT.map_lie, hA.map_lie, gkLie_tmul, one_smul]

end Langlands.RealReductive
