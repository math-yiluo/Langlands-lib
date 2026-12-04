import Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement

/-! # Exponents of cross pairs of constant terms

Elementary facts used to pass from the exponents of the two constant terms `E(λ)_Q`,
`E'(λ')_Q` to the exponents of their cross pairs (Lapid 2011, §6, Corollary 2, p.323, and §7,
pp.323–324):

* `complexParameterPairing_parameterConj`: `⟨λ̄, H⟩` is the complex conjugate of `⟨λ, H⟩`.
* `parameterConj_halfModulusParameter`: `ρ̄_P = ρ_P`.
* `complexParameterPairing_pairExponent_re`, `complexParameterPairing_pairExponent_im`:
  `Re⟨x + ȳ − 2ρ, H⟩ = Re⟨x − ρ, H⟩ + Re⟨y − ρ, H⟩` and
  `Im⟨x + ȳ − 2ρ, H⟩ = Im⟨x − ρ, H⟩ − Im⟨y − ρ, H⟩`.
* `truncatedInnerProductExponent_re_eq_add`, `truncatedInnerProductExponent_im_eq_sub`: the
  same identities for the exponent `⟨ν + ν̄' − 2ρ_S, (X − X_G)_S⟩` of a pair and the one-sided
  exponents `⟨ν − ρ_S, (X − X_G)_S⟩`, `⟨ν' − ρ_S, (X − X_G)_S⟩`.
* `simpleRootNegativeCone_eval_nu`, `simpleRootNegativeCone_add_ne_zero`,
  `simpleRootNegativeCone_add`: forms `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0` are `≤ 0` at the
  generic cocharacter and vanish there only if zero; the sum of two of them is nonzero when one
  of them is nonzero (the closed cone spanned by the negative simple roots contains no line). -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces

section Conjugation

variable {F : Type} [Field F] {P : GroupScheme (Spec (CommRingCat.of F))}

/-- `⟨λ̄, H⟩ = conj ⟨λ, H⟩` for `λ ∈ X^*(P) ⊗ ℂ` and real `H`. -/
theorem complexParameterPairing_parameterConj (x : ComplexCharacterParameter F P)
    (H : RealCharacterDual F P) :
    complexParameterPairing F P (parameterConj F P x) H =
      (starRingEnd ℂ) (complexParameterPairing F P x H) := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ => simp [parameterConj_tmul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

variable [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]

/-- The half-sum `ρ_P` of the positive roots is real: `ρ̄_P = ρ_P`. -/
theorem parameterConj_halfModulusParameter :
    parameterConj F P (halfModulusParameter F P) = halfModulusParameter F P := by
  unfold halfModulusParameter
  rw [parameterConj_tmul]
  congr 1
  apply Complex.ext <;> simp

/-- `⟨ρ_P, H⟩` is real. -/
theorem complexParameterPairing_halfModulusParameter_im (H : RealCharacterDual F P) :
    (complexParameterPairing F P (halfModulusParameter F P) H).im = 0 := by
  have h := complexParameterPairing_parameterConj (halfModulusParameter F P) H
  rw [parameterConj_halfModulusParameter] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- Real part of a pair exponent: `Re⟨x + ȳ − 2ρ, H⟩ = Re⟨x − ρ, H⟩ + Re⟨y − ρ, H⟩`, written with
`x + ρ̄ − 2ρ` and `y + ρ̄ − 2ρ` for the one-sided exponents. -/
theorem complexParameterPairing_pairExponent_re (x y : ComplexCharacterParameter F P)
    (H : RealCharacterDual F P) :
    (complexParameterPairing F P
        (x + parameterConj F P y - (2 : ℂ) • halfModulusParameter F P) H).re =
      (complexParameterPairing F P (x + parameterConj F P (halfModulusParameter F P) -
          (2 : ℂ) • halfModulusParameter F P) H).re +
      (complexParameterPairing F P (y + parameterConj F P (halfModulusParameter F P) -
          (2 : ℂ) • halfModulusParameter F P) H).re := by
  rw [parameterConj_halfModulusParameter]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, complexParameterPairing_parameterConj, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.conj_re]
  norm_num
  ring

/-- Imaginary part of a pair exponent: `Im⟨x + ȳ − 2ρ, H⟩ = Im⟨x − ρ, H⟩ − Im⟨y − ρ, H⟩`. -/
theorem complexParameterPairing_pairExponent_im (x y : ComplexCharacterParameter F P)
    (H : RealCharacterDual F P) :
    (complexParameterPairing F P
        (x + parameterConj F P y - (2 : ℂ) • halfModulusParameter F P) H).im =
      (complexParameterPairing F P (x + parameterConj F P (halfModulusParameter F P) -
          (2 : ℂ) • halfModulusParameter F P) H).im -
      (complexParameterPairing F P (y + parameterConj F P (halfModulusParameter F P) -
          (2 : ℂ) • halfModulusParameter F P) H).im := by
  have hρ := complexParameterPairing_halfModulusParameter_im H
  rw [parameterConj_halfModulusParameter]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, complexParameterPairing_parameterConj, smul_eq_mul, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.conj_im]
  norm_num
  rw [hρ]
  ring

end Conjugation

section Exponents

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hG : IsConnectedReductive G} {hi : IsMaximalSplitTorus i}
  {hν : IsGenericCocharacter i ν} {D : RelativeRootReflectionData i}

/-- The real part of the exponent `⟨ν₁ + ν̄₂ − 2ρ_S, (X − X_G)_S⟩` of a pair is the sum of the
real parts of the one-sided exponents `⟨ν_j − ρ_S, (X − X_G)_S⟩`. -/
theorem truncatedInnerProductExponent_re_eq_add (S : StandardIndex F G i ν)
    (ν₁ ν₂ : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) (X : V T) :
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
    (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).re =
      (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ (halfModulusParameter F _) X).re +
      (truncatedInnerProductExponent F i ν hG hi hν D S ν₂ (halfModulusParameter F _) X).re :=
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
  complexParameterPairing_pairExponent_re ν₁ ν₂ ((toCharacterDual F i ν S.1)
    ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) :
      V T →ₗ[ℝ] V T) X))

/-- The imaginary part of the exponent of a pair is the difference of the imaginary parts of
the one-sided exponents. -/
theorem truncatedInnerProductExponent_im_eq_sub (S : StandardIndex F G i ν)
    (ν₁ ν₂ : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) (X : V T) :
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
    letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
    (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).im =
      (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ (halfModulusParameter F _) X).im -
      (truncatedInnerProductExponent F i ν hG hi hν D S ν₂ (halfModulusParameter F _) X).im :=
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
  complexParameterPairing_pairExponent_im ν₁ ν₂ ((toCharacterDual F i ν S.1)
    ((LinearMap.id - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) :
      V T →ₗ[ℝ] V T) X))

end Exponents

section Cone

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- A form `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0` is `≤ 0` at the generic cocharacter `ν`, and
vanishes there only when it is zero. -/
theorem simpleRootNegativeCone_eval_nu (y : characterLattice T → ℝ) (hy : ∀ α, y α ≤ 0) :
    (∑ α ∈ simpleFinset ν hG hi, y α • eval T α) ((1 : ℝ) ⊗ₜ[ℤ] ν) ≤ 0 ∧
      ((∑ α ∈ simpleFinset ν hG hi, y α • eval T α) ((1 : ℝ) ⊗ₜ[ℤ] ν) = 0 →
        ∑ α ∈ simpleFinset ν hG hi, y α • eval T α = 0) := by
  have hpos : ∀ α ∈ simpleFinset ν hG hi, (0 : ℝ) < eval T α ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
    intro α hα
    rw [mem_simpleFinset] at hα
    have := (simpleRelativeRoots_subset_positive i ν hα).2
    simp only [eval_tmul, one_mul]
    exact_mod_cast this
  have hterm : ∀ α ∈ simpleFinset ν hG hi,
      (y α • eval T α) ((1 : ℝ) ⊗ₜ[ℤ] ν) ≤ 0 := by
    intro α hα
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hy α) (hpos α hα).le
  refine ⟨?_, fun h0 => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_nonpos hterm
  · rw [LinearMap.sum_apply] at h0
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 h0
    refine Finset.sum_eq_zero fun α hα => ?_
    have h1 := hzero α hα
    simp only [LinearMap.smul_apply, smul_eq_mul] at h1
    have : y α = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (hpos α hα).ne'
    simp [this]

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The closed cone spanned by the negative simple roots contains no line: if `a₁`, `a₂` lie in
it and `a₂ ≠ 0`, then `a₁ + a₂ ≠ 0`. -/
theorem simpleRootNegativeCone_add_ne_zero (y₁ y₂ : characterLattice T → ℝ)
    (hy₁ : ∀ α, y₁ α ≤ 0) (hy₂ : ∀ α, y₂ α ≤ 0)
    (h₂ : ∑ α ∈ simpleFinset ν hG hi, y₂ α • eval T α ≠ 0) :
    ∑ α ∈ simpleFinset ν hG hi, y₁ α • eval T α +
      ∑ α ∈ simpleFinset ν hG hi, y₂ α • eval T α ≠ 0 := by
  intro hsum
  obtain ⟨h₁le, -⟩ := simpleRootNegativeCone_eval_nu (ν := ν) hG hi y₁ hy₁
  obtain ⟨h₂le, h₂zero⟩ := simpleRootNegativeCone_eval_nu (ν := ν) hG hi y₂ hy₂
  have h := congrArg (fun a : V T →ₗ[ℝ] ℝ => a ((1 : ℝ) ⊗ₜ[ℤ] ν)) hsum
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at h
  exact h₂ (h₂zero (by linarith))

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The sum of two forms of the negative cone is in the negative cone. -/
theorem simpleRootNegativeCone_add (y₁ y₂ : characterLattice T → ℝ) :
    ∑ α ∈ simpleFinset ν hG hi, y₁ α • eval T α +
      ∑ α ∈ simpleFinset ν hG hi, y₂ α • eval T α =
    ∑ α ∈ simpleFinset ν hG hi, (y₁ + y₂) α • eval T α := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [add_smul]

end Cone

end Langlands.Global
