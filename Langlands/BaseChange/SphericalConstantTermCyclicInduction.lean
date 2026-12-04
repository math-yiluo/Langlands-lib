import Langlands.BaseChange.CyclicInductionDeterminantSupport
import Langlands.BaseChange.SatakeTwoBlockConstantTerm
import Langlands.BaseChange.SphericalTwoBlockConstantTermExpansion

/-! # The two-block constant term commutes with the spherical induction map -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.Correspondence Langlands.GeneralLinear Langlands.Unramified
open Langlands.GodementJacquet.TwoBlock Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockJacquet

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime]

local instance inductionCTFieldMeasurable (K : PadicField p) : MeasurableSpace K.Carrier := borel _
local instance inductionCTFieldBorel (K : PadicField p) : BorelSpace K.Carrier := ⟨rfl⟩

private theorem equal_of_satake_values (K : PadicField p) {r : ℕ}
    (f g : SphericalHeckeAlgebra K r)
    (h : ∀ (z : Fin (r + 1) → ℂˣ) (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ),
      IsSatakeCharacter K r (Eigenvalues.ofTuple z) ω → ω f = ω g) : f = g := by
  apply sub_eq_zero.mp
  apply (satakeCharacter p K r).2
  intro s ω hω
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective (r + 1) s
  rw [map_sub, h z ω hω, sub_self]

set_option maxHeartbeats 800000 in
private theorem equal_productSums_of_satake_values (K : PadicField p)
    {a b I J : ℕ}
    (f₀ : Fin I → SphericalHeckeAlgebra K a) (f₁ : Fin I → SphericalHeckeAlgebra K b)
    (g₀ : Fin J → SphericalHeckeAlgebra K a) (g₁ : Fin J → SphericalHeckeAlgebra K b)
    (h : ∀ (z : Fin (a + 1) → ℂˣ) (w : Fin (b + 1) → ℂˣ)
        (ω₀ : SphericalHeckeAlgebra K a →ₐ[ℂ] ℂ) (ω₁ : SphericalHeckeAlgebra K b →ₐ[ℂ] ℂ),
      IsSatakeCharacter K a (Eigenvalues.ofTuple z) ω₀ →
      IsSatakeCharacter K b (Eigenvalues.ofTuple w) ω₁ →
      ∑ i, ω₀ (f₀ i) * ω₁ (f₁ i) = ∑ j, ω₀ (g₀ j) * ω₁ (g₁ j)) :
    ∀ x y, ∑ i, f₀ i x * f₁ i y = ∑ j, g₀ j x * g₁ j y := by
  intro x y
  have hy (z : Fin (a + 1) → ℂˣ) (ω₀ : SphericalHeckeAlgebra K a →ₐ[ℂ] ℂ)
      (hω₀ : IsSatakeCharacter K a (Eigenvalues.ofTuple z) ω₀) :
      (∑ i, ω₀ (f₀ i) • f₁ i) = ∑ j, ω₀ (g₀ j) • g₁ j := by
    apply equal_of_satake_values K
    intro w ω₁ hω₁
    simpa only [map_sum, map_smul, smul_eq_mul] using h z w ω₀ ω₁ hω₀ hω₁
  have eval_apply {r : ℕ} (x : GeneralLinear (r + 1) K.Carrier) (f : SphericalHeckeAlgebra K r) :
      SphericalGeneration.evalAt K x f = f x := rfl
  have hx : (∑ i, f₁ i y • f₀ i) = ∑ j, g₁ j y • g₀ j := by
    apply equal_of_satake_values K
    intro z ω₀ hω₀
    have he := congrArg (SphericalGeneration.evalAt K (r := b) y) (hy z ω₀ hω₀)
    simp only [map_sum, map_smul, smul_eq_mul] at he ⊢
    simp only [eval_apply] at he
    calc ∑ i, f₁ i y * ω₀ (f₀ i) = ∑ i, ω₀ (f₀ i) * f₁ i y :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ j, ω₀ (g₀ j) * g₁ j y := he
      _ = ∑ j, g₁ j y * ω₀ (g₀ j) := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have he := congrArg (SphericalGeneration.evalAt K (r := a) x) hx
  simp only [map_sum, map_smul, smul_eq_mul] at he
  simp only [eval_apply] at he
  calc ∑ i, f₀ i x * f₁ i y = ∑ i, f₁ i y * f₀ i x := Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ j, g₁ j y * g₀ j x := he
    _ = ∑ j, g₀ j x * g₁ j y := Finset.sum_congr rfl fun j _ => mul_comm _ _

private def concatenateBlockParameters {r : ℕ} {m : Fin 2 → ℕ} (h : ∑ i, (m i + 1) = r + 1)
    (z₀ : Fin (m 0 + 1) → ℂˣ) (z₁ : Fin (m 1 + 1) → ℂˣ) : Fin (r + 1) → ℂˣ :=
  Sum.elim z₀ z₁ ∘ (blockEquiv h).symm

private theorem concatenateBlockParameters_left {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1) (z₀ : Fin (m 0 + 1) → ℂˣ) (z₁ : Fin (m 1 + 1) → ℂˣ) :
    (fun a => concatenateBlockParameters h z₀ z₁ ((succBlockShape m h).index 0 a)) = z₀ := by
  funext a
  rw [← blockEquiv_inl]
  simp [concatenateBlockParameters]

private theorem concatenateBlockParameters_right {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1) (z₀ : Fin (m 0 + 1) → ℂˣ) (z₁ : Fin (m 1 + 1) → ℂˣ) :
    (fun a => concatenateBlockParameters h z₀ z₁ ((succBlockShape m h).index 1 a)) = z₁ := by
  funext a
  rw [← blockEquiv_inr]
  simp [concatenateBlockParameters]

private theorem eulerPolynomial_concatenateBlockParameters {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1) (z₀ : Fin (m 0 + 1) → ℂˣ) (z₁ : Fin (m 1 + 1) → ℂˣ) :
    (Eigenvalues.ofTuple (concatenateBlockParameters h z₀ z₁)).eulerPolynomial =
      (Eigenvalues.ofTuple z₀).eulerPolynomial * (Eigenvalues.ofTuple z₁).eulerPolynomial := by
  simp only [Eigenvalues.eulerPolynomial_ofTuple]
  rw [← (blockEquiv h).prod_comp]
  simp only [Function.comp_def, concatenateBlockParameters, Equiv.symm_apply_apply,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

variable (F : PadicField.{u} p) (E : PadicField.{v} p)
  {rG rH : ℕ} {mG mH : Fin 2 → ℕ}
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

local notation "BG" => succBlockShape mG hG
local notation "BH" => succBlockShape mH hH
local notation "RectG" => Matrix (Fin (mG 0 + 1)) (Fin (mG 1 + 1)) F.Carrier
local notation "RectH" => Matrix (Fin (mH 0 + 1)) (Fin (mH 1 + 1)) E.Carrier

/-- The normalized constant term of an induced spherical test is the sum obtained
by applying the two smaller induction maps to the factors in a constant term expansion. -/
def SphericalConstantTermCyclicInductionAt : Prop :=
  ∀ (dxG : Measure RectG) [dxG.IsAddHaarMeasure] (dxH : Measure RectH) [dxH.IsAddHaarMeasure],
    dxG {x | ∀ i j, x i j ∈ (ValuativeRel.valuation F.Carrier).integer} = 1 →
    dxH {x | ∀ i j, x i j ∈ (ValuativeRel.valuation E.Carrier).integer} = 1 →
    ∀ (d : ℕ), rG + 1 = (rH + 1) * d → (∀ i, mG i + 1 = (mH i + 1) * d) →
    ∀ (b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH)
      (b₀ : SphericalHeckeAlgebra F (mG 0) →ₐ[ℂ] SphericalHeckeAlgebra E (mH 0))
      (b₁ : SphericalHeckeAlgebra F (mG 1) →ₐ[ℂ] SphericalHeckeAlgebra E (mH 1)),
      IsUnramifiedInductionHeckeHom F E d rG rH b →
      IsUnramifiedInductionHeckeHom F E d (mG 0) (mH 0) b₀ →
      IsUnramifiedInductionHeckeHom F E d (mG 1) (mH 1) b₁ →
    ∀ (φ : SphericalHeckeAlgebra F rG) (N : ℕ)
      (α : Fin N → SphericalHeckeAlgebra F (mG 0)) (β : Fin N → SphericalHeckeAlgebra F (mG 1)),
      (∀ L : (BG).Levi F.Carrier, (F.canonicalTopologicalData.leviHalfModulus BG L : ℂ) *
        (∫ x, φ (parabolicPoint hG (L, x)) ∂dxG) = ∑ j, α j (L 0) * β j (L 1)) →
      ∀ L : (BH).Levi E.Carrier, (E.canonicalTopologicalData.leviHalfModulus BH L : ℂ) *
        (∫ x, (b φ) (parabolicPoint hH (L, x)) ∂dxH) = ∑ j, b₀ (α j) (L 0) * b₁ (β j) (L 1)

set_option maxHeartbeats 1800000 in
theorem sphericalConstantTerm_cyclicInduction : SphericalConstantTermCyclicInductionAt F E hG hH := by
  intro dxG _ dxH _ hdxG hdxH d hn hBlocks b b₀ b₁ hb hb₀ hb₁ φ N α β hCTG
  obtain ⟨M, f₀, f₁, hCTH⟩ := exists_twoBlock_sphericalConstantTerm_expansion E hH (b φ) dxH
  suffices h : ∀ x y, ∑ j, f₀ j x * f₁ j y = ∑ i, b₀ (α i) x * b₁ (β i) y from
    fun L => (hCTH L).trans (h (L 0) (L 1))
  apply equal_productSums_of_satake_values E
  intro t₀ t₁ ωH₀ ωH₁ hH₀ hH₁
  have hd : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hn
    exact Nat.succ_ne_zero _ hn
  obtain ⟨s₀, hs₀⟩ := exists_expandedEulerPolynomial hd (hBlocks 0) (Eigenvalues.ofTuple t₀)
  obtain ⟨s₁, hs₁⟩ := exists_expandedEulerPolynomial hd (hBlocks 1) (Eigenvalues.ofTuple t₁)
  obtain ⟨z₀, rfl⟩ := Eigenvalues.ofTuple_surjective _ s₀
  obtain ⟨z₁, rfl⟩ := Eigenvalues.ofTuple_surjective _ s₁
  let z := concatenateBlockParameters hG z₀ z₁
  let t := concatenateBlockParameters hH t₀ t₁
  have hst : (Eigenvalues.ofTuple z).eulerPolynomial =
      Polynomial.expand ℂ d (Eigenvalues.ofTuple t).eulerPolynomial := by
    change (Eigenvalues.ofTuple (concatenateBlockParameters hG z₀ z₁)).eulerPolynomial =
      Polynomial.expand ℂ d (Eigenvalues.ofTuple (concatenateBlockParameters hH t₀ t₁)).eulerPolynomial
    rw [eulerPolynomial_concatenateBlockParameters, eulerPolynomial_concatenateBlockParameters,
      hs₀, hs₁, map_mul]
  obtain ⟨ωG, hωG⟩ := (satakeCharacter p F rG).1 (Eigenvalues.ofTuple z)
  obtain ⟨ωH, hωH⟩ := (satakeCharacter p E rH).1 (Eigenvalues.ofTuple t)
  obtain ⟨ωG₀, hG₀⟩ := (satakeCharacter p F (mG 0)).1 (Eigenvalues.ofTuple z₀)
  obtain ⟨ωG₁, hG₁⟩ := (satakeCharacter p F (mG 1)).1 (Eigenvalues.ofTuple z₁)
  have heG := satakeCharacter_eq_sum_of_twoBlock_constantTerm F hG dxG hdxG φ α β hCTG
    z ωG ωG₀ ωG₁ hωG ((concatenateBlockParameters_left hG z₀ z₁).symm ▸ hG₀)
    ((concatenateBlockParameters_right hG z₀ z₁).symm ▸ hG₁)
  have heH := satakeCharacter_eq_sum_of_twoBlock_constantTerm E hH dxH hdxH (b φ) f₀ f₁ hCTH
    t ωH ωH₀ ωH₁ hωH ((concatenateBlockParameters_left hH t₀ t₁).symm ▸ hH₀)
    ((concatenateBlockParameters_right hH t₀ t₁).symm ▸ hH₁)
  have hMatch := DFunLike.congr_fun (hb (Eigenvalues.ofTuple z) (Eigenvalues.ofTuple t) ωG ωH hst hωG hωH) φ
  change ωH (b φ) = ωG φ at hMatch
  rw [← heH, hMatch, heG]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := DFunLike.congr_fun (hb₀ _ _ ωG₀ ωH₀ hs₀ hG₀ hH₀) (α i)
  have h₁ := DFunLike.congr_fun (hb₁ _ _ ωG₁ ωH₁ hs₁ hG₁ hH₁) (β i)
  exact congrArg₂ (· * ·) h₀.symm h₁.symm

end Langlands.BaseChange
