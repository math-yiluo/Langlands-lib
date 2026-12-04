import Langlands.BaseChange.AuxiliaryCoefficientAutomorphism
import Langlands.BaseChange.AuxiliaryGaloisMatrix
import Langlands.BaseChange.AuxiliaryMatchingAssembly
import Langlands.Representation.Hecke.CentralCharacterTest

/-!
# Galois sums of tests on `GL_m(E)`

For a finite group of automorphisms of `E` over `F`, weights `w_τ ∈ ℂ` and a function `f₁` on
`GL_m(E)`, the Galois sum `f(h) = Σ_τ w_τ f₁(τ h)` (with `τ` acting entrywise) inherits from
`f₁`: membership in the span of supercuspidal coefficients, local constancy, the transformation
law under the scalars of `Fˣ`, compactness of the support modulo these scalars, and regular
ellipticity of the restricted support. These are the properties required of the test on
`GL_m(E)` in Henniart–Herb, *Automorphic induction for GL(n)*, Theorem 7.9 (printed p. 172); the
test used here is the Galois sum of `AuxiliaryMatchingAssembly`, a variant of the test of their
Appendix A.2 (printed p. 186).
-/

noncomputable section

open Function Langlands.JacquetLanglands

namespace Langlands.BaseChange.ResidueRigidity

universe u v

/-- Regular ellipticity is invariant under conjugation. -/
theorem isRegularElliptic_conj_iff {K : Type*} [Field K] {n : ℕ} (a b : GeneralLinear n K) :
    IsRegularElliptic (a * b * a⁻¹) ↔ IsRegularElliptic b := by
  have h : ((a * b * a⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K).charpoly =
      (b : Matrix (Fin n) (Fin n) K).charpoly := by
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj a b
  simp only [IsRegularElliptic, IsRegularSemisimple, h]

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
  [Fintype (E ≃ₐ[F] E)] {m : ℕ}

/-- **Local constancy** of a Galois sum. -/
theorem isLocallyConstant_galoisSum (hcont : ∀ τ : E ≃ₐ[F] E, Continuous (entrywiseAut τ m))
    (w : (E ≃ₐ[F] E) → ℂ) {f₁ : GeneralLinear m E → ℂ} (hf₁ : IsLocallyConstant f₁) :
    IsLocallyConstant (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h)) := by
  have : (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h)) =
      ∑ τ, fun h => w τ * f₁ (entrywiseAut τ m h) := by
    funext h
    rw [Finset.sum_apply]
  rw [this]
  refine Finset.sum_induction _ IsLocallyConstant (fun f g hf hg => hf.add hg)
    (IsLocallyConstant.const 0) fun τ _ => ?_
  exact (hf₁.comp_continuous (hcont τ)).comp (w τ * ·)

omit [TopologicalSpace E] in
/-- **Transformation under the scalars of `Fˣ`.** -/
theorem galoisSum_fieldScalar_mul (w : (E ≃ₐ[F] E) → ℂ) {f₁ : GeneralLinear m E → ℂ}
    (χ : Fˣ → ℂ) (hf₁ : ∀ c g, f₁ (fieldScalar m c * g) = χ c * f₁ g) (c : Fˣ)
    (g : GeneralLinear m E) :
    (∑ τ, w τ * f₁ (entrywiseAut τ m (fieldScalar m c * g))) =
      χ c * ∑ τ, w τ * f₁ (entrywiseAut τ m g) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, entrywiseAut_fieldScalar, hf₁]
  ring

omit [TopologicalSpace E] in
/-- **Regular ellipticity of the support.** If `f₁` vanishes off the elements whose
restriction is regular elliptic, so does its Galois sum. -/
theorem isRegularElliptic_of_galoisSum_ne_zero {d : ℕ} (b : Module.Basis (Fin d) F E)
    (w : (E ≃ₐ[F] E) → ℂ) {f₁ : GeneralLinear m E → ℂ}
    (hf₁ : ∀ h, f₁ h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h)) (h : GeneralLinear m E)
    (hh : (∑ τ, w τ * f₁ (entrywiseAut τ m h)) ≠ 0) :
    IsRegularElliptic (restrictionEmbedding b m h) := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have h1 := hf₁ _ (right_ne_zero_of_mul hτ)
  rwa [restrictionEmbedding_entrywiseAut_galoisMatrixHom, isRegularElliptic_conj_iff] at h1

/-- **Compact support modulo the scalars of `Fˣ`.** Suppose `f₁` vanishes off
`x₀ Fˣ U` for a compact set `U`, and the Galois sum `f` is locally constant and transforms
under the scalars of `Fˣ` by nonzero factors. Then the image of the support of `f` in the
quotient by the scalars of `Fˣ` is compact. -/
theorem isCompact_quotientSupport_galoisSum [IsTopologicalGroup (GeneralLinear m E)]
    (hcont : ∀ τ : E ≃ₐ[F] E, Continuous (entrywiseAut τ m))
    (w : (E ≃ₐ[F] E) → ℂ) {f₁ : GeneralLinear m E → ℂ} (x₀ : GeneralLinear m E)
    {U : Set (GeneralLinear m E)} (hU : IsCompact U)
    (hsupp : ∀ h, f₁ h ≠ 0 → ∃ c : Fˣ, ∃ k ∈ U, h = x₀ * (fieldScalar m c * k))
    (hloc : IsLocallyConstant (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h)))
    (χ : Fˣ → ℂ) (hχ : ∀ c, χ c ≠ 0)
    (hequiv : ∀ c g, (∑ τ, w τ * f₁ (entrywiseAut τ m (fieldScalar m c * g))) =
      χ c * ∑ τ, w τ * f₁ (entrywiseAut τ m g)) :
    IsCompact (Hecke.CentralCharacterTest.quotientSupport (fieldScalar (F := F) (E := E) m).range
      (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h))) := by
  set f : GeneralLinear m E → ℂ := fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h) with hfdef
  set Z : Subgroup (GeneralLinear m E) := (fieldScalar (F := F) (E := E) m).range
  have hcomm : ∀ (c : Fˣ) (g : GeneralLinear m E), fieldScalar m c * g = g * fieldScalar m c :=
    fun c g => Matrix.GeneralLinearGroup.scalar_commute _ g
  -- a compact set containing the projected support
  set K : Set (GeneralLinear m E ⧸ Z) := ⋃ τ : E ≃ₐ[F] E,
    (fun k => (QuotientGroup.mk ((entrywiseAut τ m).symm (x₀ * k)) : GeneralLinear m E ⧸ Z)) '' U
  have hK : IsCompact K := by
    refine isCompact_iUnion fun τ => hU.image ?_
    exact QuotientGroup.continuous_mk.comp ((hcont τ.symm).comp (continuous_const.mul continuous_id))
  have hsub : Hecke.CentralCharacterTest.quotientSupport Z f ⊆ K := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨c, k, hk, hck⟩ := hsupp _ (right_ne_zero_of_mul hτ)
    refine Set.mem_iUnion.2 ⟨τ, k, hk, ?_⟩
    change QuotientGroup.mk _ = QuotientGroup.mk h
    rw [QuotientGroup.eq]
    refine ⟨c, ?_⟩
    have hfix : (entrywiseAut τ m).symm (fieldScalar m c) = fieldScalar m c :=
      (MulEquiv.symm_apply_eq _).2 (entrywiseAut_fieldScalar τ m c).symm
    have hh' : h = (entrywiseAut τ m).symm (x₀ * k) * fieldScalar m c := by
      rw [← hfix, ← map_mul, mul_assoc, ← hcomm, ← hck, MulEquiv.symm_apply_apply]
    rw [hh']
    group
  -- the projected support is closed
  have hsat : QuotientGroup.mk ⁻¹' Hecke.CentralCharacterTest.quotientSupport Z f = support f := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [QuotientGroup.eq] at hyx
      obtain ⟨c, hc⟩ := hyx
      have hx : x = fieldScalar m c * y := by
        rw [hcomm, hc]
        group
      rw [mem_support, hx]
      change (∑ τ, w τ * f₁ (entrywiseAut τ m (fieldScalar m c * y))) ≠ 0
      rw [hequiv]
      exact mul_ne_zero (hχ c) hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hclosed : IsClosed (Hecke.CentralCharacterTest.quotientSupport Z f) := by
    have hs : IsClopen (support f) := (hloc.isClopen_fiber 0).compl
    exact (QuotientGroup.isQuotientMap_mk Z).isCoinducing.isClosed_preimage.mp
      (hsat ▸ hs.isClosed)
  exact hK.of_isClosed_subset hclosed hsub

section Span

variable {F : Type u} [Field F] {E : Type v} [Field E] [TopologicalSpace E] [Algebra F E]
  [Fintype (E ≃ₐ[F] E)] {m : ℕ}

/-- **Supercuspidal expansion** of a Galois sum. -/
theorem galoisSum_mem_span (hcont : ∀ τ : E ≃ₐ[F] E, Continuous (entrywiseAut τ m))
    (w : (E ≃ₐ[F] E) → ℂ) {f₁ : GeneralLinear m E → ℂ}
    (hf₁ : f₁ ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f}) :
    (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h)) ∈
      Submodule.span ℂ {f | IsSupercuspidalCoefficient f} := by
  have hcomp : ∀ τ : E ≃ₐ[F] E,
      f₁ ∘ entrywiseAut τ m ∈ Submodule.span ℂ {f | IsSupercuspidalCoefficient f} := by
    intro τ
    have hle : Submodule.span ℂ {f : GeneralLinear m E → ℂ | IsSupercuspidalCoefficient f} ≤
        (Submodule.span ℂ {f | IsSupercuspidalCoefficient f}).comap
          (LinearMap.funLeft ℂ ℂ (entrywiseAut τ m)) :=
      Submodule.span_le.2 fun f hf => Submodule.subset_span
        (isSupercuspidalCoefficient_comp (entrywiseAut τ m) (hcont τ) (hcont τ.symm)
          (fun B x => entrywiseAut_mem_unipotentSubgroup_iff τ B x) hf)
    exact hle hf₁
  have : (fun h => ∑ τ, w τ * f₁ (entrywiseAut τ m h)) =
      ∑ τ, w τ • (f₁ ∘ entrywiseAut τ m) := by
    funext h
    simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (hcomp τ)

end Span

end Langlands.BaseChange.ResidueRigidity
