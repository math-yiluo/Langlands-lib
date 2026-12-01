import Langlands.Automorphic.Unramified.WeakInduction
import Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof
import Langlands.Representation.Unramified.WeakTransfer
import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.Global.HeckeCharacterUnramifiedNorm
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily

/-!
# Existence of the numerical weak induction of a Hecke character

For a Hecke character `χ` of a finite extension `E'` of a number field `E`, there is a spectral
system of rank `[E' : E]` on the finite places of `E` that is a weak induction of `χ`
(`SpectralSystem.exists_isWeakInductionOf`). At a place `v` above which `E'/E` and `χ` are
unramified, the induced Euler polynomial `∏_w (1 - χ_w(ϖ_w) X ^ f(w|v))` does not depend on the
uniformizers, has constant coefficient one and degree `∑_w f(w|v) = [E' : E]`, so it is the Euler
polynomial of a multiset of `[E' : E]` nonzero complex numbers
(`Eigenvalues.exists_eulerPolynomial`). Both conditions hold at almost every place: a Hecke
character is unramified outside a finite set, and so is `E'/E`.
-/

noncomputable section

set_option autoImplicit false

universe uE uE'

namespace Langlands.Automorphic.Unramified.WeakInduction

open Polynomial Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField

variable {E : Type uE} {E' : Type uE'} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E']

/-- The induced Euler polynomial has constant coefficient one. -/
theorem eval_zero_inducedEulerPolynomial (χ : HeckeCharacter E') (v : FinitePlace E)
    (ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ) :
    (inducedEulerPolynomial χ v ϖ).eval 0 = 1 := by
  rw [inducedEulerPolynomial, eval_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have hf : w.1.asIdeal.inertiaDeg (𝓞 E) ≠ 0 :=
    (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 E)).ne'
  simp [zero_pow hf]

/-- Above a place where `E'/E` is unramified, the induced Euler polynomial has degree
`[E' : E]`. -/
theorem natDegree_inducedEulerPolynomial (χ : HeckeCharacter E') (v : FinitePlace E)
    (ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ)
    (hram : ∀ w : FinitePlacesAbove E' v, w.1.asIdeal.ramificationIdx (𝓞 E) = 1) :
    (inducedEulerPolynomial χ v ϖ).natDegree = Module.finrank E E' := by
  classical
  have hfactor : ∀ w : FinitePlacesAbove E' v,
      (1 - C ((χ.finiteComponent w.1 (ϖ w) : ℂˣ) : ℂ) *
        X ^ (w.1.asIdeal.inertiaDeg (𝓞 E))).natDegree = w.1.asIdeal.inertiaDeg (𝓞 E) := by
    intro w
    have hf : w.1.asIdeal.inertiaDeg (𝓞 E) ≠ 0 :=
      (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 E)).ne'
    have hc : ((χ.finiteComponent w.1 (ϖ w) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr hc)
    · rw [natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr hc), natDegree_one]
      exact Nat.pos_of_ne_zero hf
  have hne : ∀ w ∈ (Finset.univ : Finset (FinitePlacesAbove E' v)),
      (1 - C ((χ.finiteComponent w.1 (ϖ w) : ℂˣ) : ℂ) *
        X ^ (w.1.asIdeal.inertiaDeg (𝓞 E))) ≠ 0 := by
    intro w _ h
    have := hfactor w
    rw [h, natDegree_zero] at this
    exact (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 E)).ne' this.symm
  rw [inducedEulerPolynomial, natDegree_prod _ _ hne]
  simp_rw [hfactor]
  have hsum := finitePlacesAbove_sum_ramification_inertia (L := E') v
  simp only [hram, one_mul] at hsum
  exact hsum

/-- Above a place where `χ` is unramified, the induced Euler polynomial does not depend on the
uniformizers. -/
theorem inducedEulerPolynomial_eq_of_isUniformizerFamily (χ : HeckeCharacter E')
    (v : FinitePlace E) (hχ : ∀ w : FinitePlacesAbove E' v, χ.IsUnramifiedAt w.1)
    {ϖ ϖ' : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ}
    (hϖ : IsUniformizerFamily v ϖ) (hϖ' : IsUniformizerFamily v ϖ') :
    inducedEulerPolynomial χ v ϖ = inducedEulerPolynomial χ v ϖ' := by
  unfold inducedEulerPolynomial
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [HeckeCharacter.finiteComponent_eq_of_valued_eq χ (hχ w) ((hϖ w).trans (hϖ' w).symm)]

/-- At almost every place, `E'/E` and `χ` are unramified above it. -/
theorem eventually_isUnramifiedAbove (χ : HeckeCharacter E') :
    ∀ᶠ v : FinitePlace E in Filter.cofinite, IsUnramifiedAbove χ v := by
  obtain ⟨S, hS⟩ := Langlands.Global.HeckeFunctionalEquation.exists_finset_isUnramifiedAt (K := E') χ
  filter_upwards [eventually_ramificationIdx_eq_one E E',
    Langlands.Unramified.SpectralSystem.eventually_avoidsAbove (F := E) S] with v hv hvS
  exact fun w => ⟨hv w.1 w.2, hS w.1 (hvS w)⟩

omit [NumberField E] in
/-- Every uniformizer family exists. -/
theorem exists_isUniformizerFamily (v : FinitePlace E) :
    ∃ ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ,
      IsUniformizerFamily v ϖ :=
  ⟨fun w => Classical.choose (exists_uniformizer w.1),
    fun w => Classical.choose_spec (exists_uniformizer w.1)⟩

end Langlands.Automorphic.Unramified.WeakInduction

namespace Langlands.Unramified

open Polynomial

/-- A complex polynomial with constant coefficient one and degree `n` is the Euler polynomial
of `n` nonzero complex numbers. -/
theorem Eigenvalues.exists_eulerPolynomial_of_natDegree_eq (P : ℂ[X]) (hP : P.eval 0 = 1)
    {n : ℕ} (hn : P.natDegree = n) : ∃ s : Eigenvalues n, s.eulerPolynomial = P := by
  subst hn
  exact Eigenvalues.exists_eulerPolynomial P hP

namespace SpectralSystem

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.Unramified.WeakInduction

variable {E : Type uE} {E' : Type uE'} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E']

/-- Every Hecke character of `E'` has a numerical weak induction to `E`, of rank `[E' : E]`. -/
theorem exists_isWeakInductionOf (χ : HeckeCharacter E') {n : ℕ}
    (hn : n = Module.finrank E E') :
    ∃ t : SpectralSystem (FinitePlace E) n, t.IsWeakInductionOf χ := by
  classical
  have hev := eventually_isUnramifiedAbove (E := E) χ
  let T : Finset (FinitePlace E) := (Filter.eventually_cofinite.mp hev).toFinset
  have hT : ∀ v ∉ T, IsUnramifiedAbove χ v := fun v hv => by
    by_contra h
    exact hv ((Set.Finite.mem_toFinset _).mpr h)
  have hex : ∀ v ∉ T, ∃ s : Eigenvalues n, s.eulerPolynomial =
      Langlands.Automorphic.Unramified.WeakInduction.inducedEulerPolynomial χ v
        (Classical.choose (exists_isUniformizerFamily (E' := E') v)) :=
    fun v hv => Eigenvalues.exists_eulerPolynomial_of_natDegree_eq _
      (eval_zero_inducedEulerPolynomial χ v _)
      ((natDegree_inducedEulerPolynomial χ v _ fun w => (hT v hv w).1).trans hn.symm)
  refine ⟨⟨T, fun v hv => Classical.choose (hex v hv)⟩, hn, Filter.Eventually.of_forall ?_⟩
  intro v hv
  refine ⟨hT v hv, fun ϖ hϖ => ?_⟩
  change (Classical.choose (hex v hv)).eulerPolynomial = _
  rw [Classical.choose_spec (hex v hv)]
  exact inducedEulerPolynomial_eq_of_isUniformizerFamily χ v (fun w => (hT v hv w).2)
    (Classical.choose_spec (exists_isUniformizerFamily (E' := E') v)) hϖ

end SpectralSystem

end Langlands.Unramified
