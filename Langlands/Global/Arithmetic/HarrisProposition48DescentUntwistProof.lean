import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction
import Langlands.Automorphic.HeckeDeterminantTwistWeakInductionProof
import Langlands.Automorphic.DeterminantMultipleSpectrum
import Langlands.Automorphic.Unramified.WeakBaseChangeCentralCharacter

/-! # Untwisting a weakly induced descent (Henniart 2001, §5.10)

The proof of `Langlands.Global.Harris.Proposition48DescentUntwistStatement`: if the
determinant twist `T₀ = S₀ ⊗ (ψ ∘ det)` of a cyclic descent `S₀` of `S` is a weak automorphic
induction of `ξ · ((ψ η^i) ∘ N)`, then the determinant twist of `S₀` by `η^{−i}` is again a
descent of `S` and is a weak automorphic induction of `ξ`. -/

noncomputable section

universe u uF uV

set_option autoImplicit false

open scoped NumberField

namespace Langlands.Unramified.SpectralSystem

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ}

/-- Arithmetic weak base change is preserved by scaling the downstairs system by multipliers
`a v` such that, for almost every `v`, the power of `a v` to the residue degree of every place
above `v` with ramification index one is one. -/
theorem IsArithmeticWeakBaseChangeOf.scale_of_eventually_pow_eq_one
    {t : SpectralSystem (FinitePlace E) n} {s : SpectralSystem (FinitePlace F) n}
    (h : t.IsArithmeticWeakBaseChangeOf s) (a : FinitePlace F → ℂˣ)
    (ha : ∀ᶠ v in Filter.cofinite, ∀ w : FinitePlacesAbove E v,
      w.1.asIdeal.ramificationIdx (𝓞 F) = 1 → a v ^ w.1.asIdeal.inertiaDeg (𝓞 F) = 1) :
    t.IsArithmeticWeakBaseChangeOf (scale a s) := by
  filter_upwards [h, ha] with v hv hav
  obtain ⟨hs, ht, hram, heig⟩ := hv
  refine ⟨hs, ht, hram, fun w => ?_⟩
  rw [heig w, scale_eigenvalues, Eigenvalues.power_scale, hav w (hram w), Eigenvalues.scale_one]

end Langlands.Unramified.SpectralSystem

namespace Langlands.Global.HeckeCharacter

open Langlands.Global.AdelicFunctoriality

/-- The inverse of a Hecke character is the pointwise inverse. -/
theorem inv_apply {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter K)
    (x : IdeleClasses K) : (χ⁻¹) x = (χ x)⁻¹ :=
  rfl

/-- `(ψ φ)⁻¹ ψ = φ⁻¹` for Hecke characters. -/
theorem inv_mul_mul_self_eq_inv {K : Type*} [Field K] [NumberField K]
    (ψ φ : HeckeCharacter K) : (ψ * φ)⁻¹ * ψ = φ⁻¹ := by
  apply ContinuousMonoidHom.ext
  intro x
  change (ψ x * φ x)⁻¹ * ψ x = (φ x)⁻¹
  rw [mul_inv_rev, inv_mul_cancel_right]

/-- The canonical uniformizer value of a product of Hecke characters is the product of the
values. -/
theorem finiteUniformizerValue_mul {K : Type*} [Field K] [NumberField K]
    (χ ψ : HeckeCharacter K) (v : FinitePlace K) :
    (χ * ψ).finiteUniformizerValue v = χ.finiteUniformizerValue v * ψ.finiteUniformizerValue v :=
  rfl

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- If the norm pullback of `μ` to `E` is trivial, then at almost every finite place `v` of
`F` the canonical uniformizer value of `μ`, raised to the residue degree of any place above
`v` with ramification index one, is one. -/
theorem eventually_finiteUniformizerValue_pow_inertiaDeg_eq_one (μ : HeckeCharacter F)
    (hμ : μ.normComp (L := E) = 1) :
    ∀ᶠ v in Filter.cofinite, ∀ w : FinitePlacesAbove E v,
      w.1.asIdeal.ramificationIdx (𝓞 F) = 1 →
        μ.finiteUniformizerValue v ^ w.1.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  obtain ⟨U, hU⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F μ
  filter_upwards [U.eventually_cofinite_notMem] with v hv w he
  rw [← normComp_finiteUniformizerValue μ v w he (hU v hv), hμ]
  rfl

/-- If `η` is trivial on the norms from `E`, then so is `(η ^ i)⁻¹`: its norm pullback to `E`
is trivial. -/
theorem normComp_inv_pow_eq_one {η : HeckeCharacter F} (hη : η.IsTrivialOnNorm E) (i : ℕ) :
    ((η ^ i)⁻¹).normComp (L := E) = 1 := by
  apply ContinuousMonoidHom.ext
  intro x
  change ((η ^ i)⁻¹) (ideleClassNorm (K := F) (L := E) x) = 1
  rw [inv_apply, ContinuousMonoidHom.pow_apply, hη x, one_pow, inv_one]

end Langlands.Global.HeckeCharacter

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Unramified

/-- Henniart 2001, §5.10, end: the twist of the descent `S₀` by `η^{−i}` is a descent of `S`
and a weak automorphic induction of `ξ`. -/
theorem proposition48DescentUntwist : Proposition48DescentUntwistStatement.{uF, uV} := by
  intro Q D _ _ _ _
  let _ : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  intro _ r S _ _ _ _ _ η hη S₀ T₀ ψ i hc₀ hdet hT₀
  obtain ⟨P₀, PS, hPS⟩ :=
    (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{0, 0, uV, uV}
      S S₀).mp hc₀
  obtain ⟨PT, hPT⟩ :=
    (CuspidalOperatorRealization.IsoClass.isWeakAutomorphicInductionOf_iff.{0, 0, uV}
      T₀ _).mp hT₀
  let μ : HeckeCharacter Q.E := (η ^ i)⁻¹
  let ν : HeckeCharacter Q.E := (ψ * η ^ i)⁻¹
  refine ⟨(S₀.heckeDeterminantTwist μ).isoClass, ?_, ?_⟩
  · refine (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{0, 0, uV, uV}
      S _).mpr ⟨P₀.heckeDeterminantTwist μ, PS, ?_⟩
    have hbc := hPS.scale_of_eventually_pow_eq_one _
      (HeckeCharacter.eventually_finiteUniformizerValue_pow_inertiaDeg_eq_one μ
        (HeckeCharacter.normComp_inv_pow_eq_one hη.isTrivialOnNorm i))
    classical
    rw [CuspidalSpectralPresentation.heckeDeterminantTwist_spectralSystem]
    exact (SpectralSystem.isArithmeticWeakBaseChangeOf_restrict_down_iff PS.spectralSystem
      (SpectralSystem.scale μ.finiteUniformizerValue P₀.spectralSystem) _
      Finset.subset_union_left).mpr hbc
  · refine (CuspidalOperatorRealization.IsoClass.isWeakAutomorphicInductionOf_iff.{0, 0, uV}
      _ _).mpr ⟨P₀.heckeDeterminantTwist μ, ?_⟩
    have hind := heckeDeterminantTwistWeakInduction.{0, uV} Q.E Q.E' T₀ PT
      (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i)) ν hPT
    have hξ : Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i) *
        HeckeCharacter.normComp (L := Q.E') ν = Q.ξ := by
      apply ContinuousMonoidHom.ext
      intro x
      change Q.ξ x * (ψ * η ^ i) (AdelicFunctoriality.ideleClassNorm x) *
        ((ψ * η ^ i)⁻¹) (AdelicFunctoriality.ideleClassNorm x) = Q.ξ x
      rw [HeckeCharacter.inv_apply, mul_assoc, mul_inv_cancel, mul_one]
    rw [hξ] at hind
    refine hind.of_sameEulerPolynomials ?_
    have h1 := PT.sameEulerPolynomials_heckeDeterminantTwist ν
    have h2 := CuspidalOperatorRealization.sameEulerPolynomials_scale_of_isDeterminantMultiple
      S₀ T₀ P₀ PT hdet
    have h3 := P₀.sameEulerPolynomials_heckeDeterminantTwist μ
    have h4 := (SpectralSystem.sameEulerPolynomials_scale_iff ν.finiteUniformizerValue _ _).mpr h2
    rw [SpectralSystem.scale_scale] at h4
    have h5 : (fun v => ν.finiteUniformizerValue v * ψ.finiteUniformizerValue v) =
        μ.finiteUniformizerValue := by
      funext v
      rw [← HeckeCharacter.finiteUniformizerValue_mul]
      exact congrArg (fun χ : HeckeCharacter Q.E => χ.finiteUniformizerValue v)
        (HeckeCharacter.inv_mul_mul_self_eq_inv ψ (η ^ i))
    rw [h5] at h4
    exact h1.symm.trans (h4.symm.trans h3)

end Langlands.Global.Harris
