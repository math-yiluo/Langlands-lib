import Langlands.Representation.RealReductive.CartanFourierPairing
import Langlands.Representation.RealReductive.CartanInducedWeylPairing
import Langlands.Representation.RealReductive.CartanInducingWeylExpansion

/-! # The Fourier coefficient as a pairing with an induced character -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hLie : ZeroLeviLieAlgebraStatement.{u, v})
  (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {Φ Φ₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "h𝔟" => IsCompactCartan.isThetaStableCartan P.zeroLevi
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (H : Set R.zeroGroup)
local notation "NM" => Subgroup.normalizer (P.zeroLevi.cartanSubgroup 𝔟 : Set P.zeroLevi.zeroGroup)

include hR in
/-- Localizing the induced character pairing to the attaching Cartan gives
the Fourier coefficient, up to a nonzero constant independent of the test
function and its continuous extension. -/
theorem exists_fourierCoefficient_eq_mul_integral_inducedRegularCharacter
    (hM : P.zeroLevi.IsInnerType) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (hInd : InducedCartanCharacterStatement.{u, v, w} R)
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hBasic : P.IsBasicData δ ν)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘδ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    (hχπ : HasSplitCharacter R (P.normalizedInduction δ ν) χ⁻¹)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (P.normalizedInduction δ ν) χ μ Θ)
    (μH : Measure H) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (q : Measure (LeftQuotient H)) (hComp : IsCompatible H μ μH q)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} {ηI : R.rhoCover 𝔥 ΦI →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) (hUnit : ∀ x, ‖(η x : ℂ)‖ = 1)
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI) {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hDiff : R.IsRhoCoverDifferential 𝔥 ΦI ηI⁻¹ lam)
    (hν : ∀ (X : 𝔥) (Z : P.splitPart), ((X : R.lieAlgebra) : 𝔸) = (Z : 𝔸) →
      (Z : 𝔸) ∈ R.zeroGroupLieAlgebra → ν Z = lam X)
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ b : P.zeroLevi.rhoCover 𝔟 Ψ,
      (b.val.1 : G) = ((e b : R.rhoCover 𝔥 ΦI).val.1 : G) ∧
      b.val.2 = (e b : R.rhoCover 𝔥 ΦI).val.2)
    {ι : Type w'} (s : Finset ι) (hs : s.Nonempty) (n : ι → NM) {c : ℂ} (hc : c ≠ 0)
    (hExpansion : ∀ b ∈ P.zeroLevi.rhoCoverRegularSet 𝔟 Ψ,
      P.zeroLevi.weylDenominator 𝔟 Ψ b * Θδ (b.val.1 : P.zeroLevi.zeroGroup) =
        c * ∑ i ∈ s, P.zeroLevi.imaginarySignature 𝔟 Ψ
          ((Ψ).image (P.zeroLevi.normalizerTransport hM h𝔟 (n i))) *
          (↑((ηI (e (rhoCoverWeylHom hM h𝔟
            (P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ) (n i) b)))⁻¹) : ℂ)) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
    ∃ b : ℂ, b ≠ 0 ∧
      ∀ (f : R.zeroGroup → ℂ) (F : R.rhoCover 𝔥 Φ → ℂ),
        Integrable (fun g => f g * Θ g) μ →
        (∀ 𝔠 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔠 →
          R.splitRank 𝔥 < R.splitRank 𝔠 →
          ∀ (μC : Measure (R.cartanSubgroup 𝔠)) [μC.IsHaarMeasure] [IsMulRightInvariant μC]
            (qC : Measure (LeftQuotient (R.cartanSubgroup 𝔠))),
            IsCompatible (R.cartanSubgroup 𝔠) μ μC qC →
            ∀ h : R.cartanSubgroup 𝔠, R.IsRegular (h : G) →
              cartanOrbitalIntegral 𝔠 qC (h : R.zeroGroup) f = 0) →
        Continuous F → Integrable F μCover →
        (∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ q f x) →
        (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = b * ∫ g, f g * Θ g ∂μ := by
  intro μCover _
  obtain ⟨S, hS, hPair⟩ :=
    P.exists_integral_mul_inducedRegularCharacter_eq hR h𝔥 hSplit hInd hBasic hΘδ hχ hχπ hΘ hComp
  let T := P.inducingCharacterTermOnCartan hSplit Θδ ν
  let S' := S.image (fun n : N => n⁻¹)
  have hSum (h : H) :
      (∑ n ∈ S, P.inducingCharacterTerm Θδ ν (P.cartanLeviConjugate hSplit n h)) =
        ∑ n ∈ S', T (R.cartanConj 𝔥 n h) := by
    rw [Finset.sum_image (fun _ _ _ _ e => inv_injective e)]
    rfl
  let hInner := connectedRealPointsInnerType 𝔸 G R hR
  let a := P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hInner ∘ n
  obtain ⟨b, hb, hPair'⟩ := exists_integral_cartanCharacterSum_eq_fourierCoefficient
    hR h𝔥 hΦ hΦ₀ hI hAdapt μ μH q hComp hη hUnit hTransfer T S' (hS.image _) s hs a c hc
      (P.inducingCharacterTermOnCartan_weylExpansion hLie hR h𝔥 hSplit hΦ hM Θδ ν hDiff hν e he
        s n c hExpansion) μCover
  have : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable hInner h𝔥
  let k := (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ * b
  have hk : k ≠ 0 := mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hb
  refine ⟨k⁻¹, inv_ne_zero hk, fun f F hInt hHigher hF hIntF hExt => ?_⟩
  rw [hPair hInt hHigher]
  simp only [hSum]
  rw [hPair' f F hF hIntF hExt, ← mul_assoc ((Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹) b,
    show (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ * b = k from rfl,
    ← mul_assoc k⁻¹ k, inv_mul_cancel₀ hk, one_mul]

end Langlands.RealReductive.ParabolicPair
