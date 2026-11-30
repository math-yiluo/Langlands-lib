import Langlands.Global.RankinSelberg.ComplexTwoBlockLevi
import Langlands.Global.RankinSelberg.ComplexTwoBlockSmooth

/-! # The induced section of a compact profile

For a compact profile `φ` of `U(N)` with angular weights `(l₁, l₂)` and block exponents
`(q₁, q₂)`, the function `f(g) = δ_P(m(g))^(1/2) Λ_q[φ(· κ̂(g))](m(g))` on `GL_N(ℂ)`, with `κ̂(g)`
the unitary Iwasawa factor and `m(g)` the Levi part of `g κ̂(g)⁻¹`, is a smooth `U(N)`-finite
section of normalized induction from the product of the exact Whittaker models of the two
blocks. -/

noncomputable section

open scoped Classical Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSection

open Langlands.Archimedean (matrixModel unitsExtension contMDiff_of_contDiffOn unitaryCompact)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseOrthPart)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus leviProductSpan
  IsInducedSection normalizedSlice leviModulus_pos)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexCompactProfileFamily (characterList IsCompactProfile)
open ComplexJacquetContinuation (canonicalJacquetFamily)
open ComplexTwoBlockFiniteSpans (exists_reproducing)
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockLevi
open ComplexTwoBlockSmooth
open ComplexTwoBlockProfiles (contMDiff_canonicalJacquetFamily)

variable {r t : ℕ} {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
  {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ}

/-- Right translation inside the span of the translates. -/
def translateIn (φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) : translates φ →ₗ[ℂ] translates φ :=
  (translate k).restrict fun _ hG => translate_mem_translates φ k hG

@[simp] theorem translateIn_val (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ)
    (G : translates φ) : (translateIn φ k G).1 = translate k G.1 := rfl

theorem translateIn_mul (k k' : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) (G : translates φ) :
    translateIn φ (k * k') G = translateIn φ k (translateIn φ k' G) :=
  Subtype.ext (translate_translate k k' G.1).symm

variable (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ) (hφ : IsCompactProfile (join l₁ l₂) φ)
  (q₁ : Fin (r + 1) → ℂ) (q₂ : Fin (t + 1) → ℂ)

/-- The induced section `f_G(g) = δ_P(m(g))^(1/2) Λ_q[G(· κ̂(g))](m(g))`, linear in `G`. -/
def sectionMap : translates φ →ₗ[ℂ] (Langlands.GeneralLinear (r + t + 2) ℂ → ℂ) where
  toFun G g := ((Real.sqrt (leviModulus ℂ r t (leviPart g)) : ℝ) : ℂ) *
    leviFunctional μ a hφ q₁ q₂ (translateIn φ (phaseOrthPart g) G) (leviPart g)
  map_add' G H := by
    funext g
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' c G := by
    funext g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem sectionMap_apply (G : translates φ) (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    sectionMap μ a hφ q₁ q₂ G g = ((Real.sqrt (leviModulus ℂ r t (leviPart g)) : ℝ) : ℂ) *
      leviFunctional μ a hφ q₁ q₂ (translateIn φ (phaseOrthPart g) G) (leviPart g) := rfl

theorem sectionMap_mul_unitary (G : translates φ) (g : Langlands.GeneralLinear (r + t + 2) ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    sectionMap μ a hφ q₁ q₂ G (g * Unitary.toUnits k) =
      sectionMap μ a hφ q₁ q₂ (translateIn φ k G) g := by
  rw [sectionMap_apply, sectionMap_apply, leviPart_mul_unitary, phaseOrthPart_mul_unitary,
    translateIn_mul]

theorem sectionMap_unipotent_mul (G : translates φ) {v : Langlands.GeneralLinear (r + t + 2) ℂ}
    (hv : v ∈ (blockShape r t).unipotentSubgroup ℂ) (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    sectionMap μ a hφ q₁ q₂ G (v * g) = sectionMap μ a hφ q₁ q₂ G g := by
  rw [sectionMap_apply, sectionMap_apply, leviPart_unipotent_mul hv,
    phaseOrthPart_upper_mul (mem_upperUnipotent_of_mem_unipotentSubgroup hv)]

theorem translateIn_eq (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) (G : translates φ) :
    translateIn φ k G = ⟨translate k G.1, translate_mem_translates φ k G.2⟩ := rfl

theorem sectionMap_leviEmbedding_mul (G : translates φ) (m : (blockShape r t).Levi ℂ)
    (k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    sectionMap μ a hφ q₁ q₂ G ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k) =
      ((Real.sqrt (leviModulus ℂ r t m) : ℝ) : ℂ) *
        leviFunctional μ a hφ q₁ q₂ (translateIn φ k G) m := by
  rw [sectionMap_apply, leviModulus_leviPart_leviEmbedding_mul, phaseOrthPart_leviEmbedding_mul,
    translateIn_mul]
  have h := leviFunctional_translate μ a hφ q₁ q₂ (translateIn φ k G) (phaseOrthPart (levi₁ m))
    (phaseOrthPart (levi₂ m)) (leviPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k))
  have h2 : leviOf (levi₁ (leviPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k)) *
      Unitary.toUnits (phaseOrthPart (levi₁ m)))
      (levi₂ (leviPart ((blockShape r t).leviEmbedding ℂ m * Unitary.toUnits k)) *
        Unitary.toUnits (phaseOrthPart (levi₂ m))) = m := by
    rw [leviPart_leviEmbedding_mul, levi₁_leviOf, levi₂_leviOf, inv_mul_cancel_right,
      inv_mul_cancel_right, leviOf_levi]
  rw [h2] at h
  rw [translateIn_eq (diagU _ _), h]

theorem normalizedSlice_sectionMap (G : translates φ) (κ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
    normalizedSlice ℂ r t (sectionMap μ a hφ q₁ q₂ G) (Unitary.toUnits κ) =
      leviFunctional μ a hφ q₁ q₂ (translateIn φ κ G) := by
  funext m
  unfold normalizedSlice
  rw [sectionMap_leviEmbedding_mul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀,
    Complex.ofReal_one, one_mul]
  exact (Real.sqrt_pos.mpr (leviModulus_pos m)).ne'

/-! ### Smoothness -/

/-- A reproducing system for the translates of `φ`. -/
theorem exists_translatesReproducing (hφ : IsCompactProfile (join l₁ l₂) φ) :
    ∃ (K' : Finset (Matrix.unitaryGroup (Fin (r + t + 2)) ℂ))
      (e : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ),
      (∀ k, e k ∈ translates φ) ∧ ∀ v ∈ translates φ, v = ∑ k ∈ K', v k • e k := by
  have := finiteDimensional_translates hφ
  exact exists_reproducing (translates φ)

theorem sectionMap_expand (G : translates φ) (K' : Finset (Matrix.unitaryGroup (Fin (r + t + 2)) ℂ))
    (e : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ)
    (he : ∀ k, e k ∈ translates φ) (hrep : ∀ v ∈ translates φ, v = ∑ k ∈ K', v k • e k)
    (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    sectionMap μ a hφ q₁ q₂ G g = ∑ k ∈ K', G.1 (k * phaseOrthPart g) *
      (((Real.sqrt (leviModulus ℂ r t (leviPart g)) : ℝ) : ℂ) *
        leviFunctional μ a hφ q₁ q₂ ⟨e k, he k⟩ (leviPart g)) := by
  have hG : translateIn φ (phaseOrthPart g) G =
      ∑ k ∈ K', G.1 (k * phaseOrthPart g) • (⟨e k, he k⟩ : translates φ) := by
    apply Subtype.ext
    rw [translateIn_val, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact hrep _ (translate_mem_translates φ _ G.2)
  rw [sectionMap_apply, hG, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem contMDiff_sectionMap (G : translates φ) :
    ContMDiff (matrixModel ℂ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (sectionMap μ a hφ q₁ q₂ G) := by
  obtain ⟨K', e, he, hrep⟩ := exists_translatesReproducing hφ
  have hGprof : IsCompactProfile (join l₁ l₂) G.1 := translates_le_profiles hφ G.2
  have hprof : ∀ k : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ,
      ∃ Ψ : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ → ℂ, ContDiffOn ℝ ∞ Ψ {y | IsUnit y} ∧
        ∀ g : Langlands.GeneralLinear (r + t + 2) ℂ, G.1 (k * phaseOrthPart g) = Ψ g := fun k =>
    exists_contDiffOn_profile (ψ := fun x => G.1 (k * x))
      (hGprof.1.comp (continuous_const.mul continuous_id))
      (finiteDimensional_leftTranslate hGprof.2.1 k)
  choose Ψ hΨ hΨg using hprof
  let W₁ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → Matrix.unitaryGroup (Fin (t + 1)) ℂ →
      Langlands.GeneralLinear (r + 1) ℂ → ℂ := fun k y =>
    canonicalJacquetFamily μ (-a) l₁ (restrictFirst y (e k))
      (restrictFirst_mem hφ (he k) y) q₁
  let W₂ : Matrix.unitaryGroup (Fin (t + 1)) ℂ → Langlands.GeneralLinear (t + 1) ℂ → ℂ := fun y =>
    canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q₂
  refine contMDiff_of_contDiffOn (ψ := fun y => ∑ k ∈ K', Ψ k y *
      (((sqrtModulusMatrix y : ℝ) : ℂ) * ∑ y' ∈ nodes hφ,
        unitsExtension (W₁ k y') (leviMatrix₁ y) * unitsExtension (W₂ y') (leviMatrix₂ y))) ?_ ?_
  · refine ContDiffOn.sum fun k _ => (hΨ k).mul (contDiffOn_sqrtModulusMatrix.mul ?_)
    refine ContDiffOn.sum fun y' _ => (contDiffOn_first ?_).mul (contDiffOn_second ?_)
    · exact contMDiff_canonicalJacquetFamily μ (-a) l₁ _ q₁
    · exact contMDiff_canonicalJacquetFamily μ (-a) l₂ _ q₂
  · intro g
    rw [sectionMap_expand μ a hφ q₁ q₂ G K' e he hrep g]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΨg, sqrt_leviModulus_leviPart, leviFunctional_apply]
    congr 2
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [first_val, second_val]

/-! ### The induced section -/

/-- The section attached to `φ` itself. -/
def inducedSection : Langlands.GeneralLinear (r + t + 2) ℂ → ℂ :=
  sectionMap μ a hφ q₁ q₂ ⟨φ, self_mem_translates φ⟩

/-- The section is a smooth `U(N)`-finite section induced from the product of the exact
Whittaker models of the blocks. -/
theorem isInducedSection :
    IsInducedSection ℂ r t (leviProductSpan ℂ r t
      (complexWhittakerModel r (characterList l₁ q₁) a)
      (complexWhittakerModel t (characterList l₂ q₂) a)) (inducedSection μ a hφ q₁ q₂) := by
  refine ⟨contMDiff_sectionMap μ a hφ q₁ q₂ _, fun v hv g =>
    sectionMap_unipotent_mul μ a hφ q₁ q₂ _ hv g, fun k hk => ?_, ?_⟩
  · obtain ⟨κ, rfl⟩ : ∃ κ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ, Unitary.toUnits κ = k :=
      ⟨⟨k.val, hk⟩, Units.ext rfl⟩
    unfold inducedSection
    rw [normalizedSlice_sectionMap μ a hφ q₁ q₂ _ κ]
    exact leviFunctional_mem μ a hφ q₁ q₂ _
  · have := finiteDimensional_translates hφ
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (sectionMap μ a hφ q₁ q₂)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨translateIn φ ⟨k.val.val, k.2⟩ ⟨φ, self_mem_translates φ⟩, ?_⟩
    funext g
    have hkk : g * k.val =
        g * Unitary.toUnits (⟨k.val.val, k.2⟩ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :=
      congrArg _ (Units.ext rfl)
    change _ = inducedSection μ a hφ q₁ q₂ (g * k.val)
    rw [hkk, inducedSection, sectionMap_mul_unitary]

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSection
