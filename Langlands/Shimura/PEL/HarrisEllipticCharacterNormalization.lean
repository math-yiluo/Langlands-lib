import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume
import Langlands.Shimura.PEL.HarrisRegularEllipticCharacterReindexing

/-! # Reduction of the regular elliptic character sum to multiplier one -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "V" => (ℂ ⊗[L] W)
local notation "ε" => (-1 : ℂ) ^ (n - 1)

/-- The diagonal character identity on multiplier one, including the sum
over diagonal orders and the single-place rank-two identity. -/
def HarrisMultiplierOneDiagonalCharacterSumStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
    ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    ∀ μ : Measure G₁, μ.IsHaarMeasure →
    ∀ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P →
    ∀ Θ : G → ℂ, P.IsRegularCharacterFunction μ χ Θ →
    ∀ (d : I → Fin n → ℂˣ) (g : Fin n → H),
      (∀ τ, Function.Injective (d τ)) →
      (∀ i τ, pointMatrices D C (g i).val τ =
        Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d τ j : ℂ)) i τ)) →
      let value := ε * harrisSplitDiagonalCoefficientTrace D C ρ d 1
      ((¬ (n = 2 ∧ ∀ τ : I, τ = C.distinguished)) → (∑ i, Θ (g i).val⁻¹) = value) ∧
      ((n = 2 ∧ ∀ τ : I, τ = C.distinguished) → ∀ i, Θ (g i).val⁻¹ = value)

/-- Multiplier-one diagonal identities imply the regular elliptic sum over the
ordinary representatives supplied with a stable class. -/
abbrev HarrisEllipticCharacterNormalizationStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  HarrisMultiplierOneDiagonalCharacterSumStatement.{u,v,w,a,h} D C ρ →
    HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ

theorem harrisEllipticCharacterNormalization :
    HarrisEllipticCharacterNormalizationStatement.{u,v,w,a,h} D C ρ := by
  intro hOne hirr χ hχ μ hμ P hP Θ hΘ γ hγ he M
  let : Module.Finite ℚ A := D.finite_rat
  have hpos := multiplier_pos_of_isElliptic D C he
  obtain ⟨d, g, hroot, hd, hg, hs, hOrd, hExc⟩ :=
    harrisRegularEllipticCharacterReindexing D C ρ hirr χ hχ μ hμ P Θ hΘ γ hγ he M
  let r := scale σ γ
  let z := scalarCentral σ r
  let κ : ℂ := ((r : ℝ) : ℂ)⁻¹
  have hk : κ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr r.ne_zero)
  have hd0 (τ : I) (j : Fin n) : d τ j ≠ 0 := by
    have hmem : d τ j ∈ (pointMatrices D C γ τ).charpoly.roots := by
      rw [hroot]
      exact Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
    have hm := he τ (d τ j) hmem
    rintro h
    rw [h, Complex.normSq_zero] at hm
    exact (multiplier σ γ).ne_zero hm.symm
  let d₁ (τ : I) (j : Fin n) : ℂˣ := Units.mk0 (κ * d τ j) (mul_ne_zero hk (hd0 τ j))
  have hd₁ (τ : I) : Function.Injective (d₁ τ) := by
    intro i j hij
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hij
    exact hd τ (mul_left_cancel₀ hk h)
  have hscale (i : Fin n) : scale σ (g i) = r := by
    apply Units.ext
    change Real.sqrt |(multiplier σ (g i) : ℝ)| = Real.sqrt |(multiplier σ γ : ℝ)|
    rw [← multiplier_eq_of_isStablyConjugate D (hs i)]
  let g₁ (i : Fin n) : H :=
    ⟨(normalized σ (g i)).val, multiplier_normalized_eq_one D (by
      rwa [← multiplier_eq_of_isStablyConjugate D (hs i)])⟩
  have hmat (i : Fin n) (τ : I) :
      pointMatrices D C (g₁ i).val τ =
        Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d₁ τ j : ℂ)) i τ) := by
    change pointMatrices D C (normalized σ (g i)).val τ = _
    rw [pointMatrices_normalized, hscale, hg i τ, ← Matrix.diagonal_smul]
    congr 1
    funext j
    by_cases h : τ = C.distinguished <;>
      simp [harrisDiagonalOrder, d₁, κ, h, Algebra.smul_def]
  have hsplit (i : Fin n) : z.val * (g₁ i).val = g i := by
    change scalarPoint σ r * (normalized σ (g i)).val = _
    rw [← hscale i, scalarPoint_mul_normalized]
  have hval (i : Fin n) : Θ (g i)⁻¹ = (χ z : ℂ) * Θ (g₁ i).val⁻¹ := by
    rw [← hsplit i, mul_inv_rev]
    change Θ ((g₁ i).val⁻¹ * (z⁻¹).val) = _
    rw [Subgroup.mem_center_iff.mp (z⁻¹).prop _, hΘ.2.1]
    simp
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt D.rank_gt_one) Nat.zero_lt_one⟩
  have hmatLast (τ : I) : pointMatrices D C (g₁ last).val τ =
      Matrix.diagonal (fun j => (d₁ τ j : ℂ)) := by
    simpa [harrisDiagonalOrder, last] using hmat last τ
  have hcentral : D.coefficientRepresentation ρ z.val = (χ z : ℂ) • 1 :=
    LinearMap.ext (hχ z)
  have htrace : LinearMap.trace ℂ V (D.coefficientRepresentation ρ γ) =
      (χ z : ℂ) * harrisSplitDiagonalCoefficientTrace D C ρ d₁ 1 := by
    have htr := harrisEllipticCoefficientTrace D C ρ
      (g₁ last).val (g₁ last).val d₁ (IsConj.refl _) hmatLast
    have hν : multiplier σ (g₁ last).val = 1 := (g₁ last).prop
    rw [hν, map_one] at htr
    rw [harrisCoefficientTrace_stable D ρ (hs last), ← hsplit last, map_mul, hcentral,
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul, htr]
  obtain ⟨hOneOrd, hOneExc⟩ := hOne hirr χ hχ μ hμ P hP Θ hΘ d₁ g₁ hd₁ hmat
  by_cases hException : n = 2 ∧ ∀ τ : I, τ = C.distinguished
  · rw [hExc hException last, hval, hOneExc hException last, htrace]
    ring
  · rw [hOrd hException, htrace]
    simp_rw [hval, ← Finset.mul_sum, hOneOrd hException]
    ring

end Langlands.Shimura.KottwitzReal
