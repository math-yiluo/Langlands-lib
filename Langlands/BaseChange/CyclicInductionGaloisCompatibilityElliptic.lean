import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.BaseChange.CyclicInductionCharpoly

/-!
# Galois-invariant test functions with orbital integrals vanishing off the elliptic set

Let `E/F` be a cyclic extension of nonarchimedean local fields of degree `d` with generator `σ`,
and `κ` a character of `F^×` with kernel the norm group. A function `f` on `GL_m(E)` that is
invariant under the entrywise action of `σ` and whose orbital integrals vanish at the regular
semisimple elements that are not elliptic satisfies Henniart–Herb's condition
`IsKappaTransferCompatible` (Theorem 3.8 (ii))
(`isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic`). This extends
`isKappaTransferCompatible_of_entrywiseAut`, which assumes that `f` vanishes at the elements
whose characteristic polynomial is reducible. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- The function equal to `f` at the elements of `GL_m(E)` whose characteristic polynomial is
irreducible over `E`, and to `0` elsewhere. -/
noncomputable def irreducibleCharpolyPart (f : GeneralLinear m E → ℂ) : GeneralLinear m E → ℂ :=
  open Classical in fun h => if Irreducible (h : Matrix (Fin m) (Fin m) E).charpoly then f h else 0

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] in
/-- At an element with irreducible characteristic polynomial, `f` and
`irreducibleCharpolyPart f` have the same orbital integral: the characteristic polynomial is
constant on the conjugacy class. -/
theorem orbitalIntegral_irreducibleCharpolyPart (f : GeneralLinear m E → ℂ)
    (γ : GeneralLinear m E) (hγ : Irreducible (γ : Matrix (Fin m) (Fin m) E).charpoly)
    (ν : Measure (LeftQuotient (glCentralizer γ))) :
    orbitalIntegral γ ν (irreducibleCharpolyPart f) = orbitalIntegral γ ν f := by
  have h : twistedOrbitFunction (MonoidHom.id _) γ (irreducibleCharpolyPart f) =
      twistedOrbitFunction (MonoidHom.id _) γ f := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change irreducibleCharpolyPart f (a⁻¹ * γ * a) = f (a⁻¹ * γ * a)
      simp [irreducibleCharpolyPart, hγ]
  change (∫ q, twistedOrbitFunction (MonoidHom.id _) γ (irreducibleCharpolyPart f) q ∂ν) =
    ∫ q, twistedOrbitFunction (MonoidHom.id _) γ f q ∂ν
  rw [h]

/-- Henniart–Herb, §8.12 (the transfer condition for a symmetrized test function): a function
`f` on `GL_m(E)` that is invariant under the entrywise action of `σ` and whose orbital
integrals vanish at every regular semisimple element that is not elliptic
(`OrbitalIntegralsVanishOffElliptic`) satisfies the condition `IsKappaTransferCompatible` of
Theorem 3.8 (ii). -/
theorem isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic [Infinite F]
    (hσ : IsCyclicAlgebra σ d) (hm : 0 < m) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] {f : GeneralLinear m E → ℂ}
    (hinv : ∀ h, f (entrywiseAut σ m h) = f h)
    (hvan : OrbitalIntegralsVanishOffElliptic μH f) :
    IsKappaTransferCompatible b κ σ e₀ μH f := by
  have hf' := isKappaTransferCompatible_of_entrywiseAut hσ hm κ hκ b he hfix μH
    (f := irreducibleCharpolyPart f)
    (fun h => by
      have hiff := irreducible_charpoly_entrywiseAut_iff σ h
      simp only [irreducibleCharpolyPart, hinv]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (hiff.mp h₁) h₂
      · exact absurd (hiff.mpr h₂) h₁
      · rfl)
    (fun h hh => by
      by_contra hirr
      exact hh (by simp [irreducibleCharpolyPart, hirr]))
  intro x γ γ' hreg hx μT _ _ μT' _ _ ν ν' hc hc' hmap
  have hreg' : IsRegularSemisimple (restrictionEmbedding b m γ') := by
    rw [hx]
    exact (isRegularSemisimple_conj_iff x _).2 hreg
  by_cases hirr : Irreducible (γ : Matrix (Fin m) (Fin m) E).charpoly
  · have hirr' : Irreducible (γ' : Matrix (Fin m) (Fin m) E).charpoly := by
      obtain ⟨e, k, hk⟩ := exists_conj_entrywiseAut_of_restriction_conj hσ b hm hirr hreg hx
      rw [hk, charpoly_glConj, irreducible_charpoly_entrywiseAut_iff]
      exact hirr
    have h := hf' x γ γ' hreg hx μT μT' ν ν' hc hc' hmap
    rwa [orbitalIntegral_irreducibleCharpolyPart f γ hirr,
      orbitalIntegral_irreducibleCharpolyPart f γ' hirr'] at h
  · have hirr' : ¬ Irreducible (γ' : Matrix (Fin m) (Fin m) E).charpoly := by
      intro h'
      have hx'' : restrictionEmbedding b m γ =
          x⁻¹⁻¹ * restrictionEmbedding b m γ' * x⁻¹ := by
        rw [hx]
        group
      obtain ⟨e, k, hk⟩ := exists_conj_entrywiseAut_of_restriction_conj (s := γ') (γ' := γ)
        hσ b hm h' hreg' hx''
      apply hirr
      rw [hk, charpoly_glConj, irreducible_charpoly_entrywiseAut_iff]
      exact h'
    rw [hvan γ (isRegularSemisimple_of_restrictionEmbedding hσ b hreg) (fun h => hirr h.2) μT ν hc,
      hvan γ' (isRegularSemisimple_of_restrictionEmbedding hσ b hreg') (fun h => hirr' h.2)
        μT' ν' hc', mul_zero]

/-- **Transfer condition for Galois-invariant functions with orbital integrals vanishing off
the elliptic set** (Henniart–Herb, §8.12 and Theorem 3.8 (ii)). Let `F` be an infinite
nonarchimedean local field, `E` a nonarchimedean local field that is a finite-dimensional
`F`-algebra with its module topology, `σ` a generator making `E/F` cyclic of degree `d`,
`0 < m`, `κ` a character of `F^×` with kernel the norm group of `E`, `b` an `F`-basis of `E`
and `e₀ ≠ 0` with `σ e₀ = (-1)^(m(d-1)) e₀`. For Borel measurable structures on
`GL_{md}(F)` and `GL_m(E)` and a Haar measure `μH` on `GL_m(E)`, every function `f` on
`GL_m(E)` that is invariant under the entrywise action of `σ` and whose orbital integrals
vanish at every regular semisimple element that is not elliptic satisfies
`IsKappaTransferCompatible b κ σ e₀ μH f`. -/
def CyclicInductionGaloisCompatibilityEllipticStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Infinite F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ d → 0 < m →
    ∀ κ : Fˣ →* Circle, κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
      [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] (f : GeneralLinear m E → ℂ),
      (∀ h, f (entrywiseAut σ m h) = f h) → OrbitalIntegralsVanishOffElliptic μH f →
      IsKappaTransferCompatible b κ σ e₀ μH f

/-- Proof of `CyclicInductionGaloisCompatibilityEllipticStatement` by
`isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic`. -/
theorem cyclicInductionGaloisCompatibilityElliptic :
    CyclicInductionGaloisCompatibilityEllipticStatement.{u, v} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hσ hm κ hκ b e₀ he hfix _ _ _ _ μH _ f hinv hvan
  exact isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic hσ hm κ hκ b he hfix μH
    hinv hvan

end Langlands.BaseChange
