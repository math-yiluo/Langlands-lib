import Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
import Langlands.Representation.RealReductive.CartanWeylPairingLocalization

/-! # The Weyl pairing with an induced character -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Set
open scoped Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSubgroup 𝔥

/-- Localize the pairing to the attaching Cartan and sum the inducing terms over
a fixed finite set of normalizer representatives. The representatives work for
every integrable pairing with higher-rank orbital integrals zero. -/
theorem exists_integral_mul_inducedRegularCharacter_eq
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hInd : InducedCartanCharacterStatement.{u, v, w} R)
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hBasic : P.IsBasicData δ ν)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘδ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    (hχπ : ∀ (a : R.splitComponent) (x : (P.normalizedInduction δ ν).Space),
      (P.normalizedInduction δ ν).action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (P.normalizedInduction δ ν) χ μ Θ)
    {μH : Measure H} [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    {q : Measure (LeftQuotient H)} (hComp : IsCompatible H μ μH q) :
    ∃ S : Finset (Subgroup.normalizer (H : Set R.zeroGroup)), S.Nonempty ∧
      ∀ {f : R.zeroGroup → ℂ}, Integrable (fun g => f g * Θ g) μ →
        (∀ 𝔟 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔟 →
          R.splitRank 𝔥 < R.splitRank 𝔟 →
          ∀ (μB : Measure (R.cartanSubgroup 𝔟)) [μB.IsHaarMeasure] [IsMulRightInvariant μB]
            (qB : Measure (LeftQuotient (R.cartanSubgroup 𝔟))),
            IsCompatible (R.cartanSubgroup 𝔟) μ μB qB →
            ∀ h : R.cartanSubgroup 𝔟, R.IsRegular (h : G) →
              cartanOrbitalIntegral 𝔟 qB (h : R.zeroGroup) f = 0) →
        (∫ g, f g * Θ g ∂μ) = (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ *
          ∫ h : H, (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) *
            cartanOrbitalIntegral 𝔥 q (h : R.zeroGroup) f *
            (∑ n ∈ S, P.inducingCharacterTerm Θδ ν (P.cartanLeviConjugate hSplit n h)) ∂μH := by
  classical
  obtain ⟨hSupport, hValues⟩ :=
    hInd hR P δ ν hBasic μM inferInstance χM Θδ hΘδ χ hχπ μ inferInstance Θ hΘ
  have hCartan := hValues 𝔥 h𝔥
    (fun h hh => RealReductiveGroup.cartanSubgroup_mem_leviSubgroup hSplit ⟨h, hh⟩)
    μH inferInstance
  obtain ⟨S, hNonempty, hReps⟩ :=
    P.exists_ae_isLeviClassRepresentatives_cartanLeviConjugate hSplit hR h𝔥 μH
  refine ⟨S, hNonempty, ?_⟩
  intro f hInt hHigher
  rw [R.integral_mul_regularCharacter_eq_setIntegral_cartanRegularConjugates hR h𝔥 P hSplit
      hχ hΘ hInt hSupport hHigher,
    R.setIntegral_cartanRegularConjugates_mul_regularCharacter hR h𝔥 hχ hΘ hComp hInt]
  congr 1
  apply integral_congr_ae
  filter_upwards [hCartan, hReps] with h hValue hRep
  by_cases hh : R.IsRegular (h : G)
  · have hSum := (hValue hh).2 _ (hRep hh).1
    rw [Finset.sum_image (hRep hh).2] at hSum
    rw [← hSum]
    have hSquare : (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) *
        (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) = (|R.weylDiscriminant (h : G)| : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
    rw [← hSquare]
    ring
  · have hD : R.weylDiscriminant (h : G) = 0 := not_not.mp hh
    simp [hD]

end Langlands.RealReductive.ParabolicPair
