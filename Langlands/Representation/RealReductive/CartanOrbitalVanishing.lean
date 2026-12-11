import Langlands.Representation.RealReductive.CartanFourierVanishing
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.RhoCoverFourierUniqueness
import Langlands.Representation.RealReductive.RhoCoverSmoothContinuity

/-! # Descending split rank for Cartan orbital integrals -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open RealReductiveGroup
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Every regular orbital integral over this Cartan quotient vanishes, for every
Haar normalization compatible with the supplied ambient measure. -/
def CartanOrbitalVanishes (μ : Measure R.zeroGroup) (f : R.zeroGroup → ℂ)
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  ∀ (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
    IsCompatible (R.cartanSubgroup 𝔥) μ μH νH →
    ∀ h : R.cartanSubgroup 𝔥, R.IsRegular ((h : R.zeroGroup) : G) →
      cartanOrbitalIntegral 𝔥 νH (h : R.zeroGroup) f = 0

/-- The extension property used for descending split rank, specialized to a
single Schwartz function and Haar measure. -/
def HasSmoothCartanExtensions (μ : Measure R.zeroGroup) (f : R.zeroGroup → ℂ) : Prop :=
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartan 𝔥 →
    ∀ (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsCartanPositiveSystem 𝔥 Φ →
    ∀ (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH νH →
      (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
        R.splitRank 𝔥 < R.splitRank 𝔥' → CartanOrbitalVanishes μ f 𝔥') →
      ∃ F : R.rhoCover 𝔥 Φ → ℂ, R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F ∧
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ νH f x

/-- Under invariant integral extension and the Cartan coefficient formula,
vanishing of the tempered character pairings implies vanishing on every
regular θ-stable Cartan quotient. -/
theorem cartanOrbitalVanishes_of_fourier
    (hcoeff : CartanFourierCoefficientStatement.{u, v, w} R)
    (hconnected : R.IsConnectedRealPoints) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous χ)
    (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f)
    (hvanish : ∀ (τ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ → HasSplitCharacter R τ χ⁻¹ →
      IsRegularCharacterFunction (R := R) τ χ μ Θ → (∫ g, f g * Θ g ∂μ) = 0)
    (hext : HasSmoothCartanExtensions (R := R) μ f)
    {N : ℕ} (hbound : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      R.splitRank 𝔥 ≤ N) :
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      CartanOrbitalVanishes μ f 𝔥 := by
  have hall (n : ℕ) : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      N - R.splitRank 𝔥 = n → CartanOrbitalVanishes μ f 𝔥 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro 𝔥 h𝔥 hn μH _ _ νH hνH h hh
      have hhigher (𝔥' : LieSubalgebra ℝ R.lieAlgebra) (h𝔥' : R.IsThetaStableCartan 𝔥')
          (hlt : R.splitRank 𝔥 < R.splitRank 𝔥') : CartanOrbitalVanishes μ f 𝔥' := by
        have hle := hbound 𝔥' h𝔥'
        exact ih (N - R.splitRank 𝔥') (by omega) 𝔥' h𝔥' rfl
      obtain ⟨Φ, hΦ⟩ := RealReductiveGroup.exists_isCartanPositiveSystem h𝔥
      obtain ⟨F, hF, hFreg⟩ := hext 𝔥 h𝔥 Φ hΦ μH νH hνH hhigher
      have hzero := eq_zero_of_rhoCover_fourier hconnected h𝔥 Φ F
        (continuous_of_isRhoCoverSmoothOn hconnected h𝔥.1 Φ F hF)
        (cartanFourierVanishing hcoeff hconnected d μ χ hχ 𝔥 h𝔥 Φ hΦ μH νH hνH f hf
          hvanish hhigher F hF hFreg)
      obtain ⟨x, hx⟩ := R.rhoCoverProjection_surjective 𝔥 Φ h
      change x.val.1 = h at hx
      have hxreg : R.IsRegular (((x.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) :=
        hx.symm ▸ hh
      have hxmem : x ∈ R.rhoCoverRegularSet 𝔥 Φ := fun α hα =>
        RealReductiveGroup.cartanRootCharacter_ne_one_of_regular hconnected h𝔥
          ((hΦ.1 α).mpr (Or.inl hα)) x.val.1 hxreg
      have hi := hFreg x hxmem
      rw [hzero] at hi
      have hsign : (R.realRootSign 𝔥 Φ x.val.1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (RealReductiveGroup.realRootSign_ne_zero_of_isRegular hconnected h𝔥 Φ x.val.1 hxreg)
      have hden := RealReductiveGroup.weylDenominator_ne_zero_of_isRegular hconnected h𝔥 hΦ x hxreg
      have hmul :
          (R.realRootSign 𝔥 Φ x.val.1 : ℂ) * R.weylDenominator 𝔥 Φ x *
            cartanOrbitalIntegral 𝔥 νH (x.val.1 : R.zeroGroup) f = 0 := hi.symm
      simpa only [hx] using (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsign hden)
  exact fun 𝔥 h𝔥 => hall (N - R.splitRank 𝔥) 𝔥 h𝔥 rfl

end Langlands.RealReductive
