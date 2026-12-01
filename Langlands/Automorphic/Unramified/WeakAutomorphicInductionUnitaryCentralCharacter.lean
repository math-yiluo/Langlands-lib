import Langlands.Automorphic.Unramified.WeakInductionUnitaryCentralCharacter
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily
import Langlands.Automorphic.WeakAutomorphicInduction

/-! # Unitary central characters of weak automorphic inductions of unitary Hecke characters -/

noncomputable section

universe uF uE uV

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Filter Polynomial
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped NumberField

/-- A Hecke character whose values at uniformizers have absolute value one at almost every
finite place, where it is unramified, is unitary. -/
private theorem isUnitary_of_cofinite_uniformizer
    {F : Type uF} [Field F] [NumberField F] (ω : HeckeCharacter F)
    (h : ∀ᶠ v in cofinite, ω.IsUnramifiedAt v ∧ ‖(ω.finiteUniformizerValue v : ℂ)‖ = 1) :
    ω.IsUnitary := by
  let μ : HeckeCharacter F := (unitsNormRpow 1).comp ω
  have hModulus (x : IdeleClasses F) : μ x = 1 ↔ ‖(ω x : ℂ)‖ = 1 := by
    rw [← Units.val_inj]
    change ((‖(ω x : ℂ)‖ ^ (1 : ℝ) : ℝ) : ℂ) = 1 ↔ ‖(ω x : ℂ)‖ = 1
    simp
  have hfinite := eventually_cofinite.mp h
  have hμ : μ = 1 := by
    apply heckeLocalComponentRigidity F μ 1 hfinite.toFinset
    intro v hv
    have hgood : ω.IsUnramifiedAt v ∧ ‖(ω.finiteUniformizerValue v : ℂ)‖ = 1 := by
      by_contra hbad
      exact hv (hfinite.mem_toFinset.mpr hbad)
    have hIntegral : μ.IsUnramifiedAt v := by
      intro a ha
      change unitsNormRpow 1 (ω.finiteComponent v a) = 1
      rw [hgood.1 a ha, map_one]
    let G := (μ.finiteComponent v).toMonoidHom.ker
    have hG : G = ⊤ :=
      CompletionPadic.subgroup_eq_top_of_uniformizer_mem F v G
        (fun a ha => MonoidHom.mem_ker.mpr (hIntegral a ha))
        (MonoidHom.mem_ker.mpr ((hModulus _).mpr hgood.2))
    refine ⟨hIntegral, fun _ _ => rfl, ?_⟩
    apply DFunLike.ext
    intro a
    exact MonoidHom.mem_ker.mp (hG ▸ Subgroup.mem_top a : a ∈ G)
  intro x
  exact (hModulus x).mp (by rw [hμ]; rfl)

/-- At a place outside the exceptional set of a presentation, the leading coefficient of the
Euler polynomial has the absolute value of the central character at a uniformizer. -/
private theorem norm_leadingCoeff_eulerPolynomial
    {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {r : ℕ} {S : CuspidalOperatorRealization F r} {ω : HeckeCharacter F}
    (hω : S.HasCentralCharacter ω) (P : CuspidalSpectralPresentation.{uF, uV} S)
    (v : FinitePlace F) (hv : v ∉ P.exceptional) :
    ‖(P.spectralSystem.eulerPolynomial v hv).leadingCoeff‖ =
      ‖(ω.finiteUniformizerValue v : ℂ)‖ := by
  rw [S.finiteUniformizerValue_eq_elementaryCoefficient v hω P hv]
  simp [SpectralSystem.eulerPolynomial, elementaryCoefficient, ← Polynomial.coeff_natDegree]

/-- A cuspidal class over `F` that is a weak automorphic induction of a unitary Hecke
character of an extension `E` has unitary central character, at every representative. -/
theorem hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] {r : ℕ}
    (S : CuspidalOperatorRealization F r) (ξ : HeckeCharacter E) (hξ : ξ.IsUnitary)
    (h : S.isoClass.IsWeakAutomorphicInductionOf.{uF, uE, uV} ξ) :
    HasUnitaryCentralCharacter S := by
  obtain ⟨ω, hω, _⟩ := S.realization.existsUnique_hasCentralCharacter S.irreducible
  obtain ⟨P, hP⟩ :=
    (CuspidalOperatorRealization.IsoClass.isWeakAutomorphicInductionOf_iff S ξ).mp h
  refine ⟨ω, isUnitary_of_cofinite_uniformizer ω ?_, hω⟩
  obtain ⟨A, hA⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F ω
  filter_upwards [hP.2, A.eventually_cofinite_notMem, P.exceptional.eventually_cofinite_notMem]
    with v hv hvA hvP
  obtain ⟨-, hEuler⟩ := hv hvP
  refine ⟨hA v hvA, ?_⟩
  choose ϖ hϖ using fun w : FinitePlacesAbove E v => WeakInduction.exists_uniformizer w.1
  rw [← norm_leadingCoeff_eulerPolynomial hω P v hvP, hEuler ϖ hϖ,
    WeakInduction.inducedEulerPolynomial, Polynomial.leadingCoeff_prod, _root_.norm_prod]
  apply Finset.prod_eq_one
  intro w _
  have hdeg : (1 : Polynomial ℂ).degree <
      (C ((ξ.finiteComponent w.1 (ϖ w) : ℂˣ) : ℂ) *
        X ^ (w.1.asIdeal.inertiaDeg (𝓞 F))).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_C_mul_X_pow _ (Units.ne_zero _)]
    exact_mod_cast (w.1.asIdeal.inertiaDeg_pos (𝓞 F))
  rw [Polynomial.leadingCoeff_sub_of_degree_lt' hdeg, Polynomial.leadingCoeff_C_mul_X_pow,
    norm_neg]
  exact hξ _

end Langlands.Automorphic.Unramified
