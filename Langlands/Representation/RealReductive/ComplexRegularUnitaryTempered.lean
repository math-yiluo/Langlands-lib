import Langlands.Representation.RealReductive.ComplexRegularUnitaryWeights
import Langlands.Representation.RealReductive.ComplexGroupGKIrreducible
import Langlands.Representation.RealReductive.ComplexDiracBoundProof
import Langlands.Representation.RealReductive.DiracWeightInequalityProof
import Langlands.Representation.Archimedean.ComplexLanglandsLowestKTypeProof
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientProof
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof

/-!
# The regular unitary representations of `GL_n(ℂ)` are tempered principal series

For strictly decreasing `κ` and a unitary irreducible `P : ComplexGroupRepresentation n`
with the infinitesimal character of `(-w₀κ, κ)`, the `U(n)`-finite vectors of `P` are
isomorphic, as a `(𝔤𝔩_n(ℂ), U(n))`-module, to the `U(n)`-finite functions of a standard
module whose characters have exponent `0` and weights `2λ_{σ i}`, `λ = -w₀κ + ρ`
(`exists_tempered_model`).
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean Langlands.RealReductive.Dirac
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

theorem rhoC_eq (i : Fin n) :
    Langlands.Automorphic.ComplexPlaceParameter.rho n i = (glRho n i : ℂ) := by
  simp [Langlands.Automorphic.ComplexPlaceParameter.rho, glRho]

/-- A permutation of a list of values given by functions on `Fin n` is a permutation of
`Fin n`. -/
theorem exists_perm_of_perm_ofFn {f g : Fin n → ℂ} (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a, f a = g (σ a) :=
  GelfandSeparation.exists_perm_of_map_eq (by
    simpa only [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map] using
      Multiset.coe_eq_coe.mpr h)

theorem antitone_comp_sort_revPerm {α : Type*} [LinearOrder α] (f : Fin n → α) :
    Antitone fun p => f ((Tuple.sort f * (Fin.revPerm : Equiv.Perm (Fin n))) p) := by
  intro p q hpq
  exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hpq)

/-- **The regular unitary representations are tempered principal series.** -/
theorem exists_tempered_model (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (P : ComplexGroupRepresentation n)
    (hP : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ)) :
    ∃ (d : Fin n → ComplexCharacterData) (σ : Equiv.Perm (Fin n)),
      (∀ a, (d a).exponent = 0) ∧ (∀ a, ((d a).weight : ℝ) = 2 * regularWeight κ (σ a)) ∧
      ∃ A : kFiniteFunctions (complexStandardModule n (List.ofFn d)) (unitaryCompact ℂ n) →ₗ[ℂ]
          (complexFinite n P.action).toSubmodule,
        Function.Bijective A ∧
          IsComplexStandardIntertwining n (kRep P) (gkLie P) (List.ofFn d) A := by
  classical
  have hgk := isComplexGKModule P
  have hirr := isIrreducible P
  obtain ⟨ds, hlen, hord, A, hA0, hA⟩ :=
    complexLanglandsQuotient n _ (kRep P) (gkLie P) hgk hirr (isAdmissible P)
  obtain ⟨d, rfl⟩ : ∃ d : Fin n → ComplexCharacterData, List.ofFn d = ds :=
    ⟨_, ComplexPermutation.ofFn_get_eq ds hlen⟩
  have hAlie : ∀ Y f, A (complexStandardLie n (List.ofFn d) Y f) = gkLie P Y (A f) :=
    fun Y f => hA.map_lie Y f
  -- the parameters
  have hF := perm_blockExponent P _ hP (List.ofFn d) List.length_ofFn A hAlie hA0 false
  have hT := perm_blockExponent P _ hP (List.ofFn d) List.length_ofFn A hAlie hA0 true
  simp only [factorIndex, Bool.false_eq_true, ite_false, ite_true, one_ne_zero,
    List.map_ofFn] at hF hT
  obtain ⟨σ, hσ⟩ := exists_perm_of_perm_ofFn hF
  obtain ⟨σ', hσ'⟩ := exists_perm_of_perm_ofFn hT
  have hz : ∀ a, ComplexCharacterData.zExponent (d a) = (regularWeight κ (σ a) : ℂ) := by
    intro a
    have h := hσ a
    simp only [Function.comp_apply] at h
    rw [h, rhoC_eq]
    simp [baseChangeWeight, regularWeight]
  have hzb : ∀ a, ComplexCharacterData.zBarExponent (d a) =
      -(regularWeight κ (σ' a).rev : ℂ) := by
    intro a
    have h := hσ' a
    simp only [Function.comp_apply] at h
    rw [h, rhoC_eq, regularWeight_rev]
    simp [baseChangeWeight]
  set x : Equiv.Perm (Fin n) := σ.symm.trans (σ'.trans Fin.revPerm) with hxdef
  have hx : ∀ a, x (σ a) = (σ' a).rev := by
    intro a
    simp [hxdef]
  have hweight : ∀ a, ((d a).weight : ℝ) = regularWeight κ (σ a) + regularWeight κ (x (σ a)) := by
    intro a
    apply Complex.ofReal_injective
    have h1 := hz a
    have h2 := hzb a
    simp only [ComplexCharacterData.zExponent, ComplexCharacterData.zBarExponent] at h1 h2
    rw [hx a]
    push_cast
    linear_combination h1 - h2
  have hexp2 : ∀ a, 2 * (d a).exponent =
      (regularWeight κ (σ a) : ℂ) - (regularWeight κ (x (σ a)) : ℂ) := by
    intro a
    have h1 := hz a
    have h2 := hzb a
    simp only [ComplexCharacterData.zExponent, ComplexCharacterData.zBarExponent] at h1 h2
    rw [hx a]
    linear_combination h1 + h2
  -- the lowest `U(n)`-type
  set τ : Equiv.Perm (Fin n) := Tuple.sort (fun a => (d a).weight) * Fin.revPerm with hτdef
  have hτ : Antitone fun p => (d (τ p)).weight :=
    antitone_comp_sort_revPerm (fun a => (d a).weight)
  obtain ⟨v, hv⟩ := complexLanglandsLowestKType n _ (kRep P) (gkLie P) hgk hirr d hord A hA0 hA
    τ hτ
  set η : Fin n → ℝ := fun p => ((d (τ p)).weight : ℝ) with hηdef
  have hv' : GLPRV.IsHighestWeightVector (fun Z => P.lie (compactPair Z))
      (fun p => (η p : ℂ)) v := by
    have hfun : complexCompactAction (gkLie P) = fun Z => P.lie (compactPair Z) :=
      funext (complexCompactAction_gkLie P)
    rw [hfun] at hv
    refine ⟨hv.1, hv.2.1, fun p => ?_⟩
    rw [hv.2.2 p]
    simp [hηdef]
  set τ' : Equiv.Perm (Fin n) := Tuple.sort (fun p => η p - glRho n p) * Fin.revPerm
    with hτ'def
  have hτ' : Antitone fun p => η (τ' p) - glRho n (τ' p) :=
    antitone_comp_sort_revPerm (fun p => η p - glRho n p)
  -- the Dirac inequality
  have hdirac := complexDiracBound n (complexFinite n P.action).toSubmodule P.lie
    (inner_lie_complexification P) (casimirValue (baseChangeWeight κ false))
    (casimirValue (baseChangeWeight κ true)) (factorCasimir_eq P.lie _ hP false)
    (factorCasimir_eq P.lie _ hP true) (FiniteVectors.orbitSpan (kRep P) v)
    (isFiniteVector_kRep P v) (fun Z w hw => lie_compactPair_mem_orbitSpan P v Z w hw) η v
    (FiniteVectors.self_mem_orbitSpan _ v) hv' τ' hτ'
  rw [casimir_sum] at hdirac
  -- the weight inequality forces `x = 1`
  have hx1 : x = 1 := by
    by_contra hx1
    have hη : ∀ p, η p = regularWeight κ ((σ * τ) p) + regularWeight κ (x ((σ * τ) p)) :=
      fun p => hweight (τ p)
    have h1 : Antitone fun p => regularWeight κ ((σ * τ) p) +
        regularWeight κ (x ((σ * τ) p)) := by
      intro p q hpq
      dsimp only
      rw [← hη, ← hη]
      have h := hτ hpq
      simp only [hηdef]
      exact_mod_cast h
    have h2 : Antitone fun p => regularWeight κ ((σ * τ) (τ' p)) +
        regularWeight κ (x ((σ * τ) (τ' p))) - glRho n (τ' p) := by
      intro p q hpq
      dsimp only
      rw [← hη, ← hη]
      exact hτ' hpq
    have hlt := diracWeightInequality n (regularWeight κ) (two_mul_sub_le_regularWeight hκ)
      x hx1 (σ * τ) τ' h1 h2
    simp only [← hη] at hlt
    linarith
  have hσσ' : ∀ a, (σ' a).rev = σ a := by
    intro a
    rw [← hx a, hx1, Equiv.Perm.one_apply]
  have hexp : ∀ a, (d a).exponent = 0 := by
    intro a
    have h := hexp2 a
    rw [hx a, hσσ' a, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hwt : ∀ a, ((d a).weight : ℝ) = 2 * regularWeight κ (σ a) := by
    intro a
    rw [hweight a, hx a, hσσ' a]
    ring
  -- the standard module is irreducible, so `A` is bijective
  have hirrd : IsIrreducibleGKModule (complexStandardRep n (List.ofFn d))
      (complexStandardLie n (List.ofFn d)) := by
    refine complexTemperedStandardIrreducible n (List.ofFn d) List.length_ofFn ?_
    intro d₁ h₁ d₂ h₂
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h₁
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h₂
    rw [hexp i, hexp j]
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirrd.2 (LinearMap.ker A)
      (fun k f hf => by rw [LinearMap.mem_ker, hA.map_rep, LinearMap.mem_ker.mp hf, map_zero])
      (fun Y f hf => by rw [LinearMap.mem_ker, hA.map_lie, LinearMap.mem_ker.mp hf, map_zero])
      with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  exact ⟨d, σ, hexp, hwt, A, ⟨hinj, surjective_of_isComplexStandardIntertwining n hirr hA hA0⟩, hA⟩

end Langlands.RealReductive.ComplexGroupGK
