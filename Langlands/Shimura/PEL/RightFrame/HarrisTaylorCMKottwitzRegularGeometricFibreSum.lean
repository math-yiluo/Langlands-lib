import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularAdelicFibres
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularRealMass

/-! # The real and local sums in a regular geometric fibre -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "Gℝ" => (σ).Points ℝ
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "Gaway" => (σ).PrimeToPoints p
local notation "Fibre" a:max x:max =>
  {b : RegularAdelicClass D a // regularAdelicAwayClass D p a b = ConjClasses.mk x}

/-- In the fibre over an away ordinary class, a product of the real and
local factors sums to the product of their two ordinary class sums. -/
abbrev RegularGeometricFibreSumStatement : Prop :=
  ∀ (a : RegularRationalStableClass D) (x : Gaway),
    (⟨a.representative.val, x, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents →
    ∀ (rReal : ConjugacyRepresentatives (MonoidHom.id Gℝ)
        {y | KottwitzReal.IsStablyConjugate D ((σ).diagonalPoints ℝ a.representative.val) y})
      (rp : ConjugacyRepresentatives (MonoidHom.id Gp)
        {y | KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) a.representative.val) y})
      (R : Gℝ → ℂ) (P : Gp → ℂ) (w : ℂ) (term : Fibre a x → ℂ),
    (∀ y z, IsConj y z → R y = R z) →
    (∀ y z, IsConj y z → P y = P z) →
    (∀ b, term b = w * (R (Quotient.out b.val).val.1 *
      P (localSplit p σ (Quotient.out b.val).val.2).1)) →
    (∑ᶠ b, term b) = w * ((∑ i, R (rReal.rep i)) * ∑ j, P (rp.rep j))

theorem regularGeometricFibreSum : RegularGeometricFibreSumStatement D p := by
  intro a x hAway rReal rp R P w term hR hP hterm
  obtain ⟨e, he⟩ := regularAdelicFibreEquivalence D p a x hAway rReal rp
  let F : Fin rReal.count × Fin rp.count → ℂ :=
    fun i => w * (R (rReal.rep i.1) * P (rp.rep i.2))
  calc
    ∑ᶠ b, term b = ∑ᶠ b, F (e b) := by
      apply finsum_congr
      intro b
      rw [hterm b, ← hR _ _ (he b).1, ← hP _ _ (he b).2]
    _ = ∑ i, F i := by rw [finsum_comp_equiv, finsum_eq_sum_of_fintype]
    _ = _ := by
      simp only [F, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_mul]

section Elliptic

variable [IsScalarTower E K A]
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type} [AddCommGroup W] [Module L W]

private def realRepresentatives {μ : Measure (normOne σ)} {γ : Gℝ}
    (M : StableClassMeasures D C μ γ) :
    ConjugacyRepresentatives (MonoidHom.id Gℝ) {y | KottwitzReal.IsStablyConjugate D γ y} where
  count := M.size
  rep i := ⟨M.representatives i, M.inStableClass i⟩
  covers y := by
    obtain ⟨i, hi⟩ := M.exhaustive y.val y.property
    obtain ⟨g, hg⟩ := isConj_iff.mp hi
    exact ⟨i, g⁻¹, Subgroup.mem_top _, by simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hg⟩
  distinct i k h := by
    by_contra hik
    obtain ⟨g, _, hg⟩ := h
    change g⁻¹ * M.representatives i * g = M.representatives k at hg
    exact M.distinct hik (isConj_iff.mpr ⟨g⁻¹, by simpa only [inv_inv] using hg⟩)

private theorem real_average_conj {μ : Measure (normOne σ)} [μ.IsHaarMeasure]
    (f : Gℝ → ℂ) {y z : Gℝ} (h : IsConj y z) :
    (∫ g : normOne σ, orbitalTest D y f (g⁻¹ * normalized σ y * g) ∂μ) =
      ∫ g : normOne σ, orbitalTest D z f (g⁻¹ * normalized σ z * g) ∂μ := by
  obtain ⟨k, rfl⟩ := exists_normOne_conjugator D h
  simp only [orbitalTest, scale_conj D, normalized_conj D k]
  simpa only [orbitalTest, mul_inv_rev, mul_assoc] using
    (integral_mul_left_eq_self (μ := μ)
      (fun g : normOne σ => orbitalTest D y f (g⁻¹ * normalized σ y * g)) k).symm

variable [Module.Finite L W]

/-- After the real reference mass is included in each real factor as an
ambient conjugacy average, the regular elliptic real class sum in a fixed
away fibre contributes the coefficient trace. -/
abbrev RegularEllipticGeometricFibreSumStatement
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) : Prop :=
  ∀ (a : RegularRationalStableClass D) (x : Gaway),
    (⟨a.representative.val, x, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents →
    let γ := (σ).diagonalPoints ℝ a.representative.val
    ∀ (μ : Measure (normOne σ)) [μ.IsHaarMeasure] (f : Gℝ → ℂ),
    IsRegularSemisimple D C γ → IsElliptic D C γ → Continuous f →
    HasStableOrbitalValuesAt D C (L := L) (W := W) ρ μ f γ →
    ∀ (_M : StableClassMeasures D C μ γ)
      (rp : ConjugacyRepresentatives (MonoidHom.id Gp)
        {y | KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) a.representative.val) y})
      (P : Gp → ℂ) (w : ℂ) (term : Fibre a x → ℂ),
    (∀ y z, IsConj y z → P y = P z) →
    let R := fun y : Gℝ => ∫ g : normOne σ,
      orbitalTest D y f (g⁻¹ * normalized σ y * g) ∂μ
    (∀ b, term b = w * (R (Quotient.out b.val).val.1 *
      P (localSplit p σ (Quotient.out b.val).val.2).1)) →
    (∑ᶠ b, term b) = w * (LinearMap.trace ℂ (ℂ ⊗[L] W)
      (D.coefficientRepresentation ρ γ) * ∑ j, P (rp.rep j))

omit [Module.Finite L W] in
theorem regularEllipticGeometricFibreSum
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) :
    RegularEllipticGeometricFibreSumStatement D p C (L := L) (W := W) ρ := by
  intro a x hAway γ μ _ f hγ he hf hvalues M rp P w term hP R hterm
  have hsum := regularGeometricFibreSum D p a x hAway (realRepresentatives D C M) rp R P w term
    (fun _ _ h => real_average_conj D f h) hP hterm
  rw [hsum]
  congr 2
  exact regularEllipticRealMassCancellation D C ρ μ γ hγ he M f hf hvalues

end Elliptic

end Langlands.Shimura.KottwitzGlobal
