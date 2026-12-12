import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularOrbitalStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof
import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.PEL.HarrisNonEllipticVanishing

/-! # Stable orbital values from the regular compact orbital formula -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.RealReductive Langlands.RealReductive.Bridge
open scoped TensorProduct Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "V" => (ℂ ⊗[L] W)
local notation "last" =>
  (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt C.rank_gt_one) Nat.zero_lt_one⟩ : Fin n)

omit [IsScalarTower E F A] [FiniteDimensional L W] in
private theorem harrisNormOneTrace_restoreScalar {γ δ : G}
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (h : IsStablyConjugate D γ (scalarPoint σ (scale σ γ) * δ)) :
    LinearMap.trace ℂ V (D.coefficientRepresentation ρ γ) =
      (χ (scalarCentral σ (scale σ γ)) : ℂ) * LinearMap.trace ℂ V (D.coefficientRepresentation ρ δ) := by
  let z := scalarCentral σ (scale σ γ)
  have hz : D.coefficientRepresentation ρ z.val = (χ z : ℂ) • 1 :=
    LinearMap.ext (hχ z)
  rw [harrisCoefficientTrace_stable D ρ h]
  change LinearMap.trace ℂ V (D.coefficientRepresentation ρ (z.val * δ)) = _
  rw [map_mul, hz, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

variable [Module.Finite ℚ A]

omit [FiniteDimensional L W] in
private theorem harrisNormOneTrace_lastOrder
    (hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished)
    (d : I → Fin n → ℂˣ) (k : Fin n → (S).maximalCompact)
    (hdiag : ∀ i τ, pointMatrices D C (k i).val.val τ =
      Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d τ j : ℂ)) i τ)) :
    LinearMap.trace ℂ V (D.coefficientRepresentation ρ (k last).val.val) =
      harrisSplitDiagonalCoefficientTrace D C ρ d 1 := by
  let δ : G := (k last).val.val
  have hdiagLast (τ : I) : pointMatrices D C δ τ = Matrix.diagonal (fun j => (d τ j : ℂ)) := by
    simpa [δ, harrisDiagonalOrder] using hdiag last τ
  have hδ : δ ∈ (R).zeroGroup := (k last).val.property
  rw [show (R).zeroGroup = normOne σ from
    zeroGroup_eq_normOne σ (D.realPositiveKottwitzHom C)] at hδ
  have hν : δ ∈ (multiplier σ).ker :=
    normOne_eq_multiplier_ker_of_rank D C hr ▸ hδ
  change multiplier σ δ = 1 at hν
  simpa only [hν, map_one] using harrisEllipticCoefficientTrace D C ρ δ δ d
    (IsConj.refl _) hdiagLast

omit [FiniteDimensional L W] in
/-- Averaging the coefficient traces of the compact orders gives the
coefficient trace of the unpermuted diagonal. -/
theorem harrisNormOneEulerPoincareTraceSum
    (hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (γ : G) (d : I → Fin n → ℂˣ) (k : Fin n → (S).maximalCompact)
    (hdiag : ∀ i τ, pointMatrices D C (k i).val.val τ =
      Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d τ j : ℂ)) i τ))
    (hstable : ∀ i, IsStablyConjugate D γ (scalarPoint σ (scale σ γ) * (k i).val.val)) :
    (∑ i, LinearMap.trace ℂ V (D.coefficientRepresentation ρ (k i).val.val) / (n : ℂ)) =
      harrisSplitDiagonalCoefficientTrace D C ρ d 1 := by
  let tr (i : Fin n) := LinearMap.trace ℂ V (D.coefficientRepresentation ρ (k i).val.val)
  have htr (i : Fin n) : tr i = tr last :=
    mul_left_cancel₀ (Units.ne_zero (χ (scalarCentral σ (scale σ γ))))
      ((harrisNormOneTrace_restoreScalar D ρ hχ (hstable i)).symm.trans
        (harrisNormOneTrace_restoreScalar D ρ hχ (hstable last)))
  change (∑ i, tr i / (n : ℂ)) = _
  calc
    (∑ i, tr i / (n : ℂ)) = ∑ _i : Fin n, tr last / (n : ℂ) :=
      Finset.sum_congr rfl fun i _ => congrArg (· / (n : ℂ)) (htr i)
    _ = tr last := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt D.rank_gt_one).ne')
    _ = _ := harrisNormOneTrace_lastOrder D C ρ hr d k hdiag

set_option maxHeartbeats 900000 in
/-- The regular compact orbital formula and the sum of character quotients
give the stable orbital values after extension along the positive split centre. -/
theorem harrisNormOneStableTestValues
    (hOrb : HarrisNormOneRegularOrbitalStatement D C)
    (hLim : HarrisStableOrbitalEllipticLimitStatement D C ρ)
    (hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished)
    {μ : Measure G₁} (hμ : IsHaarMeasure μ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : TestFunction σ χ) (f₀ : (R).zeroGroup → ℂ)
    (hf : ∀ g : G₁, f₀ (harrisNormOneSectionEquiv D C g) = f.toFun g)
    (hzero : ∀ δ : (S).zeroGroup, (S).IsRegular (δ : (R).zeroGroup) →
      ¬ (S).IsEllipticRegular (δ : (R).zeroGroup) →
      ∀ m : OrbitalMeasureData (harrisNormOneMeasure D C μ) δ,
        orbitalIntegralOn m (fun x => f₀ x) = 0)
    (denom numer : (S).maximalCompact → ℂ)
    (hcompact : ∀ k : (S).maximalCompact, (S).IsEllipticRegular k.val →
      ∀ m : OrbitalMeasureData (harrisNormOneMeasure D C μ)
        (⟨k.val, (S).maximalCompact_le_zeroGroup k.property⟩ : (S).zeroGroup),
        (m.centralizer Set.univ).toReal * denom k * orbitalIntegralOn m (fun x => f₀ x) = numer k)
    (hsum : ∀ (γ : G) (d : I → Fin n → ℂˣ) (k : Fin n → (S).maximalCompact),
      (∀ τ, Function.Injective (d τ)) →
      (∀ i τ, pointMatrices D C (k i).val.val τ =
        Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d τ j : ℂ)) i τ)) →
      (∀ i, IsStablyConjugate D γ (scalarPoint σ (scale σ γ) * (k i).val.val)) →
      (∀ i, denom (k i) ≠ 0) ∧
      (∑ i, numer (k i) / denom (k i)) = harrisSplitDiagonalCoefficientTrace D C ρ d 1) :
    HasStableOrbitalValues D C ρ μ f.toFun := by
  have hregular : HasRegularStableOrbitalValues D C ρ μ f.toFun := by
    intro γ hγ M
    obtain ⟨hNe, hEl⟩ := hOrb hr μ hμ γ M hγ
    refine ⟨fun h => hNe h χ f f₀ hf hzero, ?_⟩
    intro he
    obtain ⟨d, j, k, m, hd, hdiag, hEll, hstable, hmass, hval⟩ := hEl he
    obtain ⟨hden, hsumValue⟩ := hsum γ d k hd hdiag hstable
    let vol : ℂ := ((M.compactForm he).measure Set.univ).toReal
    have hvol : vol ≠ 0 := Complex.ofReal_ne_zero.mpr (M.compactForm he).volume_pos.ne'
    have hterm (i : Fin M.size) :
        orbitalIntegralOn (m i) (fun x => f₀ x) = (numer (k (j i)) / denom (k (j i))) / vol := by
      have h := hcompact (k (j i)) (hEll (j i)) (m i)
      rw [hmass i] at h
      apply (eq_div_iff hvol).2
      apply (eq_div_iff (hden (j i))).2
      calc
        _ = vol * denom (k (j i)) * orbitalIntegralOn (m i) (fun x => f₀ x) := by ac_rfl
        _ = _ := h
    have hReindex :
        (∑ i, numer (k (j i)) / denom (k (j i))) = ∑ i, numer (k i) / denom (k i) :=
      Fintype.sum_equiv j _ _ (fun _ => rfl)
    rw [hval χ f f₀ hf, compactFormSign_eq_one_of_isRegularSemisimple D C hγ, one_mul]
    simp_rw [hterm]
    rw [← Finset.sum_div, hReindex, hsumValue, ← mul_div_assoc]
    rw [harrisNormOneTrace_restoreScalar D ρ hχ (hstable last),
      harrisNormOneTrace_lastOrder D C ρ hr d k hdiag]
  apply hasStableOrbitalValues_of_hasStableOrbitalValuesAt D C ρ f
  intro γ hγ M
  exact ⟨fun h => harrisStableOrbitalNonEllipticVanishing D C χ μ hμ f
      (HasRegularStableOrbitalValues.nonEllipticVanishing D C ρ hregular) γ hγ h M,
    fun he => hLim χ μ hμ f hregular γ hγ he M⟩

end Langlands.Shimura.KottwitzReal
