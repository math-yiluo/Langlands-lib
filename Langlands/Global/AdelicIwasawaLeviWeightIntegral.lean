import Langlands.Global.AdelicIwasawaDiscreteLeviQuotient
import Langlands.Global.AdelicLeviQuotientWeightProportionality

/-! # Integrals over `Γ \ G(𝔸)` of functions that split in Iwasawa coordinates

Let `P = M U` be a parabolic subgroup of `G`, `μ_M` a Haar measure of `M(𝔸)` compatible with the
Haar measure of `G(𝔸)` for the Iwasawa decomposition `G(𝔸) = U(𝔸) M(𝔸) K`, `Γ ⊆ P(F)` a
discrete subgroup with Levi part `Γ_M ⊆ M(F)` such that a fundamental domain of `Γ ∩ U(𝔸)` in
`U(𝔸)` has mass `1` for the normalized Haar measure of `U(𝔸)`, and `Φ` a function on
`Γ U(𝔸) \ G(𝔸)` which in Iwasawa coordinates has the form
`δ_P(m)⁻¹ Φ(m k) = Θ(Y(m)) G₀(k, m)`, where `Y(m) ∈ ℝ^n` are coordinates of `H_P(m)`, `Θ` is a
measurable integrable function on `ℝ^n`, and `G₀` is invariant under the split component `A_M`.
The module combines the Iwasawa integration formula of
`Langlands.Global.AdelicIwasawaDiscreteLeviQuotient` with the proportionality of weighted
integrals of `Langlands.Global.AdelicLeviQuotientWeightProportionality`: if `β(Y(m)) G₀(k, m)` is
integrable on `K × Γ_M \ M(𝔸)` for a measurable weight `β` of integral `1`, then `Φ` is
integrable on `Γ \ G(𝔸)` and `∫ Φ = (∫ Θ) · ∫ β(Y(m)) G₀(k, m)`
(`ParabolicIwasawaMeasure.integrable_and_integral_quotient_of_levi_weight`).

The factorization of `I_Q` through the Levi integral (Lapid 2011, §7, p.324) uses this form to
separate the integral over the split component from the Levi integral. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Set
open scoped CategoryTheory.MonObj ENNReal NNReal CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme EisensteinConstantTerm
open InducedInnerProductIntegrable (parameterPower_mul continuous_parameterPower)

namespace ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
  [IsClosedImmersion (iU ≫ p).hom.hom.left] (l : M ⟶ P)

local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
local notation "iG" => (ContinuousMonoidHom.toMonoidHom (map F P G p))
local notation "inclM" => (ContinuousMonoidHom.toMonoidHom (map F M P l))
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Pₐ" => AdelicGroupPoints F P
local notation "Mₐ" => AdelicGroupPoints F M
local notation "Uₐ" => AdelicGroupPoints F U

variable [IsIso (subgroupMultiplication l iU)]
  (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)

set_option quotPrecheck false in
local notation "proj" => (ContinuousMonoidHom.toMonoidHom (map F P M (leviRetraction l iU hU.1.isNormal)))

variable (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]

local notation "S" => (SubgroupFunctor.range (iU ≫ p))

variable [hN : IsClosed (AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range (iU ≫ p)) : Set (AdelicGroupPoints F G))]

local instance : LocallyCompactSpace N := hN.locallyCompactSpace
local instance : PolishSpace N := hN.polishSpace
local notation "μN" => (AdelicSubgroupPoints.normalizedHaarMeasure F G S)

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "μK" => (compactHaarProbability F G K hKc)

open PositiveRealTorus in
include hU in
/-- **Integration over `Γ \ G(𝔸)` of a function that splits in Iwasawa coordinates.** Let `μ_M`
be compatible with the Haar measure of `G(𝔸)` for the Iwasawa decomposition; let `Γ ⊆ P(F)`,
`Γ_M ⊆ M(F)` and `Δ = Γ ∩ N` be as in `integrable_integral_quotient_iff_levi`, with a fundamental
domain of `Δ` in `N = U(𝔸)` of mass `1` for its normalized Haar measure; let `a : A → M` be
a central split torus of `M` with `M(𝔸) = A(𝔸)^+ × M(𝔸)¹`, `f` an additive homeomorphism of
`A(𝔸)^+` onto `ℝ^n`, and `Y : M(𝔸) → ℝ^n` a measurable function, left invariant under `Γ_M`, with
`Y(n b) = f(b)` for `n ∈ M(𝔸)¹`. Let `Φ` be a measurable function on `G(𝔸)`, left invariant under
`Γ` and under `N`, such that `δ_P(m)⁻¹ Φ(m k) = Θ(Y(m)) G₀(k, m)` for `m ∈ M(𝔸)`, `k ∈ K`, where
`Θ` is measurable and integrable on `ℝ^n` and `G₀` is jointly measurable, left invariant under
`Γ_M` in `m`, with `G₀(k, n b) = G₀(k, n)`. If `β(Y(m)) G₀(k, m)` is integrable on
`K × Γ_M \ M(𝔸)` for a measurable weight `β` with `∫ β = 1`, then `Φ` is integrable on
`Γ \ G(𝔸)` for the quotient of the Haar measure, and
`∫_{Γ \ G(𝔸)} Φ = (∫ Θ) · ∫_{K × Γ_M \ M(𝔸)} β(Y(m)) G₀(k, m)`. -/
theorem integrable_and_integral_quotient_of_levi_weight
    (hμM : IsIwasawaCompatibleMeasure K hKc p iU l μM)
    (Γ : Subgroup Gₐ) (hΓr : Γ ≤ rationalSubgroup F G) (hΓp : Γ ≤ MonoidHom.range iG)
    (ΓM : Subgroup Mₐ) (hΓM : IsDiscrete (ΓM : Set Mₐ)) (hΓMr : ΓM ≤ rationalSubgroup F M)
    (hLevi : ∀ m ∈ ΓM, iG (inclM m) ∈ Γ) (hproj : ∀ x : Pₐ, iG x ∈ Γ → proj x ∈ ΓM)
    (Δ : Subgroup N) (hΔd : IsDiscrete (Δ : Set N)) (hΔ : ∀ u : N, u ∈ Δ ↔ u.val ∈ Γ)
    (hprob : IsProbabilityMeasure (Measure.restrict μN (LeftCosetSpace.fundamentalDomain Δ hΔd)))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
    (hi : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]
    (I : Type) [Fintype I] (eA : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral a) {n : ℕ}
    (f : intrinsicSubgroup F A ≃ₜ (Fin n → ℝ)) (hf : ∀ b b', f (b * b') = f b + f b')
    {Y : Mₐ → Fin n → ℝ} (hYm : Measurable Y) (hYΓ : ∀ g₀ ∈ ΓM, ∀ m, Y (g₀ * m) = Y m)
    (hY : ∀ (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      Y ((n₁ : Mₐ) * positivePointMap F M A a b) = f b)
    {G₀ : K → Mₐ → ℂ} (hGm : Measurable fun z : K × Mₐ => G₀ z.1 z.2)
    (hGΓ : ∀ k, ∀ g₀ ∈ ΓM, ∀ m, G₀ k (g₀ * m) = G₀ k m)
    (hGA : ∀ k (n₁ : normOneSubgroup F M) (b : intrinsicSubgroup F A),
      G₀ k ((n₁ : Mₐ) * positivePointMap F M A a b) = G₀ k (n₁ : Mₐ))
    {β Θ : (Fin n → ℝ) → ℂ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hβ : Integrable (fun z : K × LeftCosetSpace ΓM => β (Y z.2.out) * G₀ z.1 z.2.out)
      (Measure.prod μK (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)))
    (hΘm : Measurable Θ) (hΘ : Integrable Θ)
    {Φ : Gₐ → ℂ} (hΦm : Measurable Φ) (hΦΓ : ∀ d ∈ Γ, ∀ g, Φ (d * g) = Φ g)
    (hΦN : ∀ (u : N) (g : Gₐ), Φ (u.val * g) = Φ g)
    (hsplit : ∀ (k : K) (m : Mₐ),
      (inverseModulus l m : ℂ) * Φ (iG (inclM m) * k.val) = Θ (Y m) * G₀ k m) :
    Integrable (fun q : LeftCosetSpace Γ => Φ q.out)
        (LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
          (Measure.haar : Measure Gₐ)) ∧
      ∫ q : LeftCosetSpace Γ, Φ q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
            (Measure.haar : Measure Gₐ)) =
        (∫ y, Θ y) * ∫ z : K × LeftCosetSpace ΓM, β (Y z.2.out) * G₀ z.1 z.2.out
          ∂(Measure.prod μK (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) := by
  obtain ⟨hiff, hint⟩ := integrable_integral_quotient_iff_levi p iU l hU μM hKc hμM Γ hΓr hΓp ΓM
    hΓM hΓMr hLevi hproj Δ hΔd hΔ hprob Φ hΦm hΦΓ hΦN
  obtain ⟨h1, h2⟩ := InducedInnerProductIntegrable.integrable_and_integral_weight_mul a hi I eA hc
    μK ΓM hΓM (fun g₀ hg₀ => rationalSubgroup_le_normOneSubgroup F M (hΓMr hg₀)) μM f hf hYm hYΓ hY
    hGm hGΓ hGA hβm hβ1 hβ hΘm hΘ
  have hfun : (fun z : K × LeftCosetSpace ΓM =>
      (inverseModulus l z.2.out : ℂ) * Φ (iG (inclM z.2.out) * z.1.val)) =
      fun z : K × LeftCosetSpace ΓM => Θ (Y z.2.out) * G₀ z.1 z.2.out :=
    funext fun z => hsplit z.1 z.2.out
  rw [hfun] at hiff hint
  exact ⟨hiff.mpr h1, hint.trans h2⟩

end ParabolicIwasawaMeasure

end Langlands.Global.AdelicGroupPoints
