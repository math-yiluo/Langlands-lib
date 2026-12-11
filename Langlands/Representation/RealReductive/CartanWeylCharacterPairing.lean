import Langlands.Representation.RealReductive.CartanWeylIntegral
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.RegularCharacterInnerConjugation

/-! # Weyl integration of a regular character pairing -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Set
open scoped Langlands.RealReductive

open private cartanIntegral from Langlands.Representation.RealReductive.CartanWeylIntegral

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v, w} G}
  {χ : R.splitComponent →* ℂˣ} {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {Θ : R.zeroGroup → ℂ}

/-- A regular character is invariant under conjugation at each regular
element of the norm-one group. -/
theorem regularCharacter_innerConj_eq (hR : R.IsInnerType) (hχ : Continuous χ)
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (x : R.zeroGroup) {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    Θ (x⁻¹ * g * x) = Θ g := by
  have hΘ' := R.isRegularCharacterFunction_innerConj hR x hΘ
  have he := ae_eq_of_hasTraceOn hR π χ (Units.continuous_val.comp hχ) μ
    (fun f hf => ⟨hΘ'.2.1 f hf, hΘ'.2.2 f hf⟩)
    (fun f hf => ⟨hΘ.2.1 f hf, hΘ.2.2 f hf⟩)
  exact eqOn_open_of_ae_eq (ae_restrict_of_ae he) R.isOpen_regularZeroGroup hΘ'.1 hΘ.1 hg

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {μH : Measure (R.cartanSubgroup 𝔥)} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
  {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}

/-- Pull the regular character out of the orbital integral on a regular
Cartan orbit. -/
theorem cartanOrbitalIntegral_mul_regularCharacter (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hχ : Continuous χ)
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ) (f : R.zeroGroup → ℂ)
    {h : R.cartanSubgroup 𝔥} (hh : R.IsRegular (h : G)) :
    cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) (fun g => f g * Θ g) =
      cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f * Θ h := by
  have hC : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {(h : R.zeroGroup)} :=
    fun _ hy => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hy h.2).eq
  have he :
      centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup) (fun g => f g * Θ g) =
        fun q => centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup) f q * Θ h := by
    funext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [centralizingOrbitFunction_mk hC, centralizingOrbitFunction_mk hC,
      regularCharacter_innerConj_eq (connectedRealPointsInnerType 𝔸 G R hR) hχ hΘ x hh]
  simp only [cartanOrbitalIntegral, he, integral_mul_const]

/-- Weyl integration on the regular conjugates of a single Cartan rewrites
the character pairing as the character times the weighted orbital integral. -/
theorem setIntegral_cartanRegularConjugates_mul_regularCharacter
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (hComp : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) {f : R.zeroGroup → ℂ}
    (hInt : Integrable (fun g => f g * Θ g) μ) :
    (∫ g in R.cartanRegularConjugates 𝔥, f g * Θ g ∂μ) =
      (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ *
        ∫ h : R.cartanSubgroup 𝔥,
          ((|R.weylDiscriminant (h : G)| : ℝ) : ℂ) * cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f *
            Θ h ∂μH := by
  rw [(cartanIntegral R hR h𝔥 μ μH ν hComp (fun g => f g * Θ g) hInt).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with h
  by_cases hh : R.IsRegular (h : G)
  · rw [cartanOrbitalIntegral_mul_regularCharacter hR h𝔥 hχ hΘ f hh, mul_assoc]
  · have hD : R.weylDiscriminant (h : G) = 0 := not_not.mp hh
    simp [hD]

omit [μ.IsHaarMeasure] in
/-- The pairing on a regular Cartan class vanishes if its regular elements
are outside the conjugates of the inducing Levi. -/
theorem setIntegral_cartanRegularConjugates_eq_zero_of_not_conj_into_levi
    (P : ParabolicPair R)
    (hSupport : ∀ᵐ g : R.zeroGroup ∂μ, R.IsRegular (g : G) →
      (∀ x : G, x * (g : G) * x⁻¹ ∉ P.leviSubgroup) → Θ g = 0)
    (hOutside : ∀ h : R.cartanSubgroup 𝔥, R.IsRegular (h : G) →
      ∀ x : G, x * (h : G) * x⁻¹ ∉ P.leviSubgroup)
    (f : R.zeroGroup → ℂ) :
    ∫ g in R.cartanRegularConjugates 𝔥, f g * Θ g ∂μ = 0 := by
  rw [← integral_zero R.zeroGroup ℂ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hSupport, ae_restrict_mem (R.measurableSet_cartanRegularConjugates 𝔥)]
      with g hg hmem
  obtain ⟨x, h, hh, heq⟩ := hmem
  subst g
  have hRegular : R.IsRegular ((↑(x⁻¹ * (h : R.zeroGroup) * x) : G)) := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.isRegular_conjugate_iff (x : G)⁻¹ (h : G)).mpr hh
  have hNotLevi (y : G) : y * (↑(x⁻¹ * (h : R.zeroGroup) * x) : G) * y⁻¹ ∉
      P.leviSubgroup := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [show y * ((x : G)⁻¹ * (h : G) * (x : G)) * y⁻¹ =
      (y * (x : G)⁻¹) * (h : G) * (y * (x : G)⁻¹)⁻¹ by group]
    exact hOutside h hh (y * (x : G)⁻¹)
  rw [hg hRegular hNotLevi, mul_zero]

end Langlands.RealReductive.RealReductiveGroup
