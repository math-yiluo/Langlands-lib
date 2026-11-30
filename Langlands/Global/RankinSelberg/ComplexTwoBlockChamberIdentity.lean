import Langlands.Global.RankinSelberg.ComplexTwoBlockSection
import Langlands.Global.RankinSelberg.ComplexTwoBlockOpenCellIdentity
import Langlands.Global.RankinSelberg.ComplexJacquetChamberConvergence
import Langlands.Global.RankinSelberg.ComplexGodementGeneratorFamily

/-! # The two-block Jacquet integral on the chambers

For block exponents `q₁`, `q₂` in the strict chambers of the two blocks and `s` with the twisted
exponent of `GL_N(ℂ)` in the strict chamber, the canonical Jacquet family of `GL_N(ℂ)` of a
compact profile `φ` at the twisted exponent, evaluated at the identity, equals the integral over
`X` of `f(w u'(X)) H(w u'(X))^s ψ_(-a)(X_(t,0))`, where `f` is the section induced from the Levi
functional of `φ`. The proof writes the open-cell integral of `GL_N` over `N_N` in the
coordinates `diag(A, D) u'(X)` and evaluates the inner integrals over `A` and `D` as the
open-cell integrals of the two blocks. -/

noncomputable section

open MeasureTheory
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockChamberIdentity

open Langlands.GeneralLinear (weylLong)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseOrthPart)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus heightPower openCellWeyl
  openCellUnipotent leviModulus_mul normalizedAbs)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexCompactProfileFamily (characterList IsCompactProfile standardSection standardSection_mem)
open ComplexGodementJacquetComparison (openCellIntegral)
open ComplexGodementGeneratorFamily (isStrictlyDominant_characterList)
open ComplexJacquetChamberConvergence (complexJacquetOpenCellConvergence)
open ComplexJacquetChamberHolomorphic (chamber)
open ComplexJacquetContinuation (canonicalJacquetFamily canonicalJacquetFamily_properties)
open ComplexJacquetUnipotentMeasure (entryHaar entryHaar_sigmaFinite)
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockStandard (twistExponent standardSection_upper_mul
  standardSection_twist_leviOf_mul)
open Langlands.Archimedean.ComplexMaximalParabolicIntegration (det_upperUnipotent)
open ComplexTwoBlockLevi
open ComplexTwoBlockSection
open ComplexTwoBlockUnipotentMeasure (blockElement columnMeasure columnsMatrix
  integral_eq_integral_blockElement)
open ComplexTwoBlockOpenCellIdentity (weylLong_mul_blockElement
  complexWhittakerCharacter_blockElement)

local notation "N" => GeneralLinear.upperUnipotent

local instance chamberUnipotentMeasurable (m : ℕ) : MeasurableSpace (N m ℂ) := borel _
local instance chamberUnipotentBorel (m : ℕ) : BorelSpace (N m ℂ) := ⟨rfl⟩

variable {r t : ℕ}

/-- The open cell `w u'(X)`, with `X` given by its columns. -/
def openCell (X : Fin (r + 1) → Fin (t + 1) → ℂ) : Langlands.GeneralLinear (r + t + 2) ℂ :=
  openCellWeyl ℂ r t * openCellUnipotent ℂ r t (columnsMatrix X)

/-- Open-cell integrands of standard sections on the chambers are integrable. -/
theorem integrable_openCell_standardSection {n : ℕ} (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ)
    {l : Fin (n + 1) → ℤ} {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℂ → ℂ}
    (hψ : IsCompactProfile l ψ) {q : Fin (n + 1) → ℂ} (hq : q ∈ chamber n)
    (g : Langlands.GeneralLinear (n + 1) ℂ) :
    Integrable (fun u : N (n + 1) ℂ => standardSection q ψ (weylLong (n + 1) ℂ * u.val * g) *
      complexWhittakerCharacter a u.val) (entryHaar μ (n + 1)) := by
  have h := complexJacquetOpenCellConvergence n μ _ _
    (Langlands.Archimedean.ComplexStrictLanglandsQuotient.isPhasePower (characterList l q))
    (isStrictlyDominant_characterList l hq) _ (standardSection_mem hψ q).1 g
  have hθ : Continuous (fun u : N (n + 1) ℂ => complexWhittakerCharacter a u.val) := by
    unfold complexWhittakerCharacter
    exact (complexScaledCharacter a).continuous_complex.comp (continuous_finsetSum _ fun i _ =>
      (GeneralLinear.UpperUnipotent.entry i.castSucc i.succ).continuous)
  refine h.mul_of_top_left (memLp_top_of_bound hθ.aestronglyMeasurable 1
    (ae_of_all _ fun u => ?_))
  simp [complexWhittakerCharacter]

/-- Conjugation by the Levi preserves the unipotent radical. -/
theorem leviEmbedding_conj_mem (m : (blockShape r t).Levi ℂ)
    {v : Langlands.GeneralLinear (r + t + 2) ℂ} (hv : v ∈ (blockShape r t).unipotentSubgroup ℂ) :
    (blockShape r t).leviEmbedding ℂ m * v * ((blockShape r t).leviEmbedding ℂ m)⁻¹ ∈
      Langlands.GeneralLinear.upperUnipotent (r + t + 2) ℂ := by
  obtain ⟨w, hw, rfl⟩ := hv
  apply mem_upperUnipotent_of_mem_unipotentSubgroup
  refine ⟨(blockShape r t).leviInParabolic ℂ m * w * ((blockShape r t).leviInParabolic ℂ m)⁻¹,
    (inferInstance : ((blockShape r t).unipotentRadical ℂ).Normal).conj_mem w hw _, rfl⟩

/-- The modulus is unchanged by left multiplication of the blocks by unimodular matrices. -/
theorem leviModulus_leviOf_mul (m : (blockShape r t).Levi ℂ) (x : Langlands.GeneralLinear (r + 1) ℂ)
    (y : Langlands.GeneralLinear (t + 1) ℂ)
    (hx : ‖((x : Langlands.GeneralLinear (r + 1) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ = 1)
    (hy : ‖((y : Langlands.GeneralLinear (t + 1) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ = 1) :
    leviModulus ℂ r t (leviOf (x * levi₁ m) (y * levi₂ m)) = leviModulus ℂ r t m := by
  rw [leviOf_mul, leviModulus_mul, ← leviOf_levi m, levi₁_leviOf, levi₂_leviOf]
  unfold leviModulus normalizedAbs
  change ((‖((x : Langlands.GeneralLinear (r + 1) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^
      Module.finrank ℝ ℂ) ^ (t + 1) /
    (‖((y : Langlands.GeneralLinear (t + 1) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^
      Module.finrank ℝ ℂ) ^ (r + 1)) * _ = _
  rw [hx, hy, one_pow, one_pow, one_pow, div_one, one_mul]

theorem norm_det_weylLong_mul (n : ℕ) (u : N n ℂ) :
    ‖((weylLong n ℂ * u.val : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
  rw [Units.val_mul, Matrix.det_mul, det_upperUnipotent, mul_one]
  have h : (weylLong n ℂ : Langlands.GeneralLinear n ℂ) * weylLong n ℂ = 1 :=
    Langlands.GeneralLinear.weylLong_mul_self n ℂ
  have h2 := congrArg (fun g : Langlands.GeneralLinear n ℂ =>
    ((g : Matrix (Fin n) (Fin n) ℂ).det)) h
  simp only [Units.val_mul, Matrix.det_mul, Units.val_one, Matrix.det_one] at h2
  have h3 : ‖((weylLong n ℂ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ ^ 2 = 1 := by
    rw [sq, ← norm_mul, h2, norm_one]
  have hn := norm_nonneg ((weylLong n ℂ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ).det
  nlinarith [h3]

variable (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
  {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hφ : IsCompactProfile (join l₁ l₂) φ)

/-- The open-cell integrand of `GL_N` at `diag(A, D) u'(X)`, after the block formula. -/
theorem integrand_blockElement {q₁ : Fin (r + 1) → ℂ} {q₂ : Fin (t + 1) → ℂ} (s : ℂ)
    (A : N (t + 1) ℂ) (D : N (r + 1) ℂ) (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    standardSection (n := r + t + 1 + 1) (twistExponent q₁ q₂ s) φ
        (weylLong (r + t + 1 + 1) ℂ * (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) *
          1) * complexWhittakerCharacter (r := r + t + 1) (-a)
            (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) =
      Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
          (Real.log (leviModulus ℂ r t (leviPart (openCell X))) : ℂ)) *
        ((Real.sqrt (leviModulus ℂ r t (leviPart (openCell X))) : ℝ) : ℂ) *
        (complexScaledCharacter (-a)).complex (X 0 (Fin.last t)) *
        ∑ y ∈ nodes hφ,
          (standardSection q₂ (kernel hφ y)
              (weylLong (t + 1) ℂ * A.val * levi₂ (leviPart (openCell X))) *
            complexWhittakerCharacter (-a) A.val) *
          (standardSection q₁ (restrictFirst y (translate (phaseOrthPart (openCell X)) φ))
              (weylLong (r + 1) ℂ * D.val * levi₁ (leviPart (openCell X))) *
            complexWhittakerCharacter (-a) D.val) := by
  set g := openCell X
  set m := leviPart g
  set κ := phaseOrthPart g
  obtain ⟨v, hv, hb⟩ := exists_borelPart_eq g
  have hg : g = v * (blockShape r t).leviEmbedding ℂ m * Unitary.toUnits κ := by
    rw [← hb, borelPart_mul]
  set h := leviOf (weylLong (r + 1) ℂ * D.val) (weylLong (t + 1) ℂ * A.val)
  have hwb : weylLong (r + t + 1 + 1) ℂ * (blockElement r t A D X : Langlands.GeneralLinear (r + t + 2) ℂ) *
      1 = ((blockShape r t).leviEmbedding ℂ h * v * ((blockShape r t).leviEmbedding ℂ h)⁻¹) *
        ((blockShape r t).leviEmbedding ℂ (leviOf (weylLong (r + 1) ℂ * D.val * levi₁ m)
          (weylLong (t + 1) ℂ * A.val * levi₂ m)) * Unitary.toUnits κ) := by
    rw [mul_one, weylLong_mul_blockElement]
    change (blockShape r t).leviEmbedding ℂ h * g = _
    rw [hg]
    have hm : leviOf (weylLong (r + 1) ℂ * D.val * levi₁ m) (weylLong (t + 1) ℂ * A.val * levi₂ m) =
        h * m := by
      rw [← leviOf_levi m, leviOf_mul, levi₁_leviOf, levi₂_leviOf]
    rw [hm, map_mul]
    group
  rw [hwb, standardSection_upper_mul _ _ (leviEmbedding_conj_mem h hv)]
  have hdec : ∀ x y, φ (diagU x y * κ) = ∑ y' ∈ nodes hφ,
      restrictFirst y' (translate κ φ) x * kernel hφ y' y := fun x y =>
    decomposition hφ (translate_mem_translates φ κ (self_mem_translates φ)) x y
  rw [standardSection_twist_leviOf_mul q₁ q₂ s φ κ (nodes hφ) _ _ hdec,
    complexWhittakerCharacter_blockElement, ComplexTwoBlockOpenCellIdentity.complexScaledCharacter_neg]
  have hδ : leviModulus ℂ r t (leviOf (weylLong (r + 1) ℂ * D.val * levi₁ m)
      (weylLong (t + 1) ℂ * A.val * levi₂ m)) = leviModulus ℂ r t m :=
    leviModulus_leviOf_mul m _ _ (norm_det_weylLong_mul (r + 1) D) (norm_det_weylLong_mul (t + 1) A)
  rw [hδ]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The chamber identity.** -/
theorem chamber_identity {q₁ : Fin (r + 1) → ℂ} {q₂ : Fin (t + 1) → ℂ} {s : ℂ}
    (hq₁ : q₁ ∈ chamber r) (hq₂ : q₂ ∈ chamber t)
    (hQ : twistExponent q₁ q₂ s ∈ chamber (r + t + 1)) :
    canonicalJacquetFamily (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ (twistExponent q₁ q₂ s) 1 =
      ∫ X, inducedSection μ a hφ q₁ q₂ (openCell X) * heightPower ℂ r t s (openCell X) *
        (complexScaledCharacter (-a)).complex (X 0 (Fin.last t)) ∂(columnMeasure μ r t) := by
  have := entryHaar_sigmaFinite μ (t + 1)
  have := entryHaar_sigmaFinite μ (r + 1)
  rw [(canonicalJacquetFamily_properties (r := r + t + 1) μ (-a) (join l₁ l₂) φ hφ).2.2.2 _ hQ 1]
  unfold openCellIntegral
  rw [integral_eq_integral_blockElement μ
    (integrable_openCell_standardSection (n := r + t + 1) μ (-a) hφ hQ 1)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  simp only [integrand_blockElement a hφ s]
  set g := openCell X
  set m := leviPart g
  set κ := phaseOrthPart g
  have hint₂ : ∀ y, Integrable (fun A : N (t + 1) ℂ => standardSection q₂ (kernel hφ y)
      (weylLong (t + 1) ℂ * A.val * levi₂ m) * complexWhittakerCharacter (-a) A.val)
        (entryHaar μ (t + 1)) := fun y =>
    integrable_openCell_standardSection μ (-a) (kernel_mem hφ y) hq₂ _
  have hint₁ : ∀ y, Integrable (fun D : N (r + 1) ℂ =>
      standardSection q₁ (restrictFirst y (translate κ φ)) (weylLong (r + 1) ℂ * D.val * levi₁ m) *
        complexWhittakerCharacter (-a) D.val) (entryHaar μ (r + 1)) := fun y =>
    integrable_openCell_standardSection μ (-a)
      (restrictFirst_mem hφ (translate_mem_translates φ κ (self_mem_translates φ)) y) hq₁ _
  rw [integral_const_mul, integral_finsetSum _ fun y _ => (hint₂ y).mul_prod (hint₁ y)]
  have hprod : ∀ y ∈ nodes hφ, ∫ p : N (t + 1) ℂ × N (r + 1) ℂ,
      (standardSection q₂ (kernel hφ y) (weylLong (t + 1) ℂ * p.1.val * levi₂ m) *
          complexWhittakerCharacter (-a) p.1.val) *
        (standardSection q₁ (restrictFirst y (translate κ φ))
            (weylLong (r + 1) ℂ * p.2.val * levi₁ m) *
          complexWhittakerCharacter (-a) p.2.val) ∂((entryHaar μ (t + 1)).prod (entryHaar μ (r + 1))) =
      (∫ A : N (t + 1) ℂ, standardSection q₂ (kernel hφ y) (weylLong (t + 1) ℂ * A.val * levi₂ m) *
          complexWhittakerCharacter (-a) A.val ∂(entryHaar μ (t + 1))) *
        ∫ D : N (r + 1) ℂ, standardSection q₁ (restrictFirst y (translate κ φ))
            (weylLong (r + 1) ℂ * D.val * levi₁ m) * complexWhittakerCharacter (-a) D.val
          ∂(entryHaar μ (r + 1)) := fun y _ =>
    integral_prod_mul (fun A : N (t + 1) ℂ => standardSection q₂ (kernel hφ y)
        (weylLong (t + 1) ℂ * A.val * levi₂ m) * complexWhittakerCharacter (-a) A.val)
      (fun D : N (r + 1) ℂ => standardSection q₁ (restrictFirst y (translate κ φ))
        (weylLong (r + 1) ℂ * D.val * levi₁ m) * complexWhittakerCharacter (-a) D.val)
  rw [Finset.sum_congr rfl hprod]
  have hdec : ∀ x y, (translateIn φ κ ⟨φ, self_mem_translates φ⟩).1 (diagU x y) =
      ∑ y' ∈ nodes hφ, (⟨restrictFirst y' (translate κ φ),
        restrictFirst_mem hφ (translate_mem_translates φ κ (self_mem_translates φ)) y'⟩ :
          ComplexTwoBlockProfiles.profiles l₁).1 x *
        (⟨kernel hφ y', kernel_mem hφ y'⟩ : ComplexTwoBlockProfiles.profiles l₂).1 y := fun x y =>
    decomposition hφ (translate_mem_translates φ κ (self_mem_translates φ)) x y
  rw [inducedSection, sectionMap_apply, leviFunctional_chamber μ a hφ hq₁ hq₂ _ (nodes hφ) _ _ hdec,
    ComplexTwoBlockLeviIwasawa.heightPower_eq_leviPart]
  unfold openCellIntegral
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockChamberIdentity
