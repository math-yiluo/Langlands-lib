import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Representation.RankinSelberg.ConjugateZetaIntegrals
import Langlands.Representation.Shahidi.EqualRankMellinKernel
import Langlands.Representation.Shahidi.PairingMeasure
import Langlands.Representation.Unitary.HermitianDual

/-! # The unipotent unfolding of the equal-rank exchange Mellin integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.QuotientIntegration

open MeasureTheory ProbabilityTheory Topology
open scoped ProbabilityTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [SFinite μH] [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {ν : Measure (LeftQuotient H)}

/-- Weil's formula for an absolutely integrable complex function on the group. -/
theorem IsCompatible.integral_quotientAverage_of_integrable
    (hν : IsCompatible H μG μH ν) (hH : IsClosed (H : Set G)) {f : G → ℂ}
    (hi : Integrable f μG) :
    Integrable (quotientAverage H μH f) ν ∧
      (∫ g, f g ∂μG) = ∫ q, quotientAverage H μH f q ∂ν := by
  let κ := orbitKernel H hH μH
  have hκ (q : LeftQuotient H) (C : Set G) (hC : IsCompact C) : κ q C ≠ ⊤ := by
    induction q using Quotient.inductionOn with
    | h g =>
      have he : IsClosedEmbedding (fun h : H => h.val * g) :=
        (Homeomorph.mulRight g).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
      change orbitKernel H hH μH (Quotient.mk _ g) C ≠ ⊤
      rw [orbitKernel_mk, Measure.map_apply he.continuous.measurable hC.measurableSet]
      exact (he.isCompact_preimage hC).measure_lt_top.ne
  have : IsSFiniteKernel κ := kernel_isSFinite_of_compact_finite κ hκ
  have hcomp : κ ∘ₘ ν = μG := orbitKernel_comp H hH μH μG ν hν
  have hF : Integrable f ((κ ∘ₖ Kernel.const Unit ν) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, hcomp]
  have he : (fun q => ∫ g, f g ∂κ q) = quotientAverage H μH f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      have he : IsClosedEmbedding (fun h : H => h.val * g) :=
        (Homeomorph.mulRight g).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
      change (∫ x, f x ∂orbitKernel H hH μH (Quotient.mk _ g)) =
        quotientAverage H μH f (Quotient.mk _ g)
      rw [orbitKernel_mk, quotientAverage_mk, he.measurableEmbedding.integral_map]
  refine ⟨?_, ?_⟩
  · have h := hF.integral_comp
    rw [Kernel.const_apply, he] at h
    exact h
  · have h := Kernel.integral_comp hF
    rw [Kernel.comp_const, Kernel.const_apply, hcomp, Kernel.const_apply, he] at h
    exact h

end Langlands.QuotientIntegration

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance glTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear (n + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (n + 1)

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "N" => upperUnipotent (n + 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient n F.Carrier
local notation "Row" => Fin (n + 1) → F.Carrier

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- The inverse-character functional on the actual smooth dual of an
admissible unitary representation, identified by its invariant form. -/
def hermitianDualWhittakerFunctional
    (ℓ₂ : glFunctionals ψ n π₂) (b : InvariantPositiveForm π₂)
    (hπ₂ : IsAdmissible π₂)
    (hc : ∀ K : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ K) :
    glInverseFunctionals ψ n (smoothContragredient π₂) := by
  let e := b.smoothDualEquiv hc hπ₂
  let ℓ : SmoothDual π₂ →ₗ[ℂ] ℂ :=
    { toFun := fun x => starRingEnd ℂ (ℓ₂.val (e.symm x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, starRingEnd_self_apply,
          RingHom.id_apply] }
  refine ⟨ℓ, fun u x => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective x
  have hact : smoothContragredient π₂ u.val (e v) = e (π₂ u.val v) :=
    (b.toSmoothDual_apply_action hπ₂.1 u.val v).symm
  rw [hact]
  change starRingEnd ℂ (ℓ₂.val (e.symm (e (π₂ u.val v)))) =
    (inverseStandardCharacter ψ n u : ℂ) * starRingEnd ℂ (ℓ₂.val (e.symm (e v)))
  rw [e.symm_apply_apply, e.symm_apply_apply, ℓ₂.property, map_mul,
    ← standardCharacter_scale_neg_one_apply, standardCharacter_scale_neg_one]

theorem hermitianDualWhittakerFunctional_apply
    (ℓ₂ : glFunctionals ψ n π₂) (b : InvariantPositiveForm π₂) (hπ₂ : IsAdmissible π₂)
    (hc : ∀ K : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ K)
    (v : V₂) :
    (hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc).val (b.toSmoothDual hπ₂.1 v) =
      starRingEnd ℂ (ℓ₂.val v) := by
  change starRingEnd ℂ (ℓ₂.val ((b.smoothDualEquiv hc hπ₂).symm
    ((b.smoothDualEquiv hc hπ₂) v))) = _
  rw [LinearEquiv.symm_apply_apply]

variable [MeasurableSpace (GeneralLinear (n + 1) F.Carrier)]
  [BorelSpace (GeneralLinear (n + 1) F.Carrier)]
  [MeasurableSpace (upperUnipotent (n + 1) F.Carrier)]
  [BorelSpace (upperUnipotent (n + 1) F.Carrier)]
  [MeasurableSpace (LeftUnipotentQuotient n F.Carrier)]
  [BorelSpace (LeftUnipotentQuotient n F.Carrier)]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3200 in
/-- The exchange Mellin integral is the second vector's Whittaker value
times the equal-rank JPSS integral. The group and quotient measures are
related by the Weil formula for the same unipotent pairing measure. -/
theorem equalRankExchangeMellin_eq_zeta
    (η : Measure G) [IsFiniteMeasureOnCompacts η]
    (dn : Measure N) [SFinite dn] [dn.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dn]
    (ν : Measure Q) (hν : IsCompatible N η dn ν)
    (ℓ₁ : glFunctionals ψ n π₁) (ℓ₂ : glFunctionals ψ n π₂) (b : InvariantPositiveForm π₂)
    (hπ₂ : IsAdmissible π₂)
    (hc : ∀ K : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ K)
    (hb : IsWhittakerPairingNormalized ψ n π₂ b ℓ₂ dn)
    (s : ℂ) (v₁ : V₁) (v₂ w : V₂) (h₂ : ℓ₂.val v₂ ≠ 0) (Φ : SchwartzBruhat Row) :
    let f (g : G) := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁.val (b.rightFunctional w)
      v₁ v₂ g * Φ (lastRow g)
    let W := coefficientMap π₁ ℓ₁ v₁
    let W' := coefficientMap (smoothContragredient π₂)
      (hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc) (b.toSmoothDual hπ₂.1 w)
    Integrable f η →
      EqualRankConverges ψ (normalizedAbsoluteValue T) ν W W' Φ s ∧
        (∫ g, f g ∂η) = ℓ₂.val v₂ *
          equalRankIntegral ψ (normalizedAbsoluteValue T) ν W W' Φ s := by
  let f (g : G) := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁.val (b.rightFunctional w)
    v₁ v₂ g * Φ (lastRow g)
  let W := coefficientMap π₁ ℓ₁ v₁
  let W' := coefficientMap (smoothContragredient π₂)
    (hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc) (b.toSmoothDual hπ₂.1 w)
  let a := normalizedAbsoluteValue T
  dsimp only
  intro hi
  change Integrable f η at hi
  let := (T).generalLinearLocallyCompactSpace r
  let := (T).generalLinearSecondCountableTopology r
  let := (T).fieldT2
  have hN : IsClosed (N : Set G) := UpperUnipotent.isClosed
  obtain ⟨hzi, hz⟩ := hν.integral_quotientAverage_of_integrable hN hi
  have hW' (g : G) : W'.val g = starRingEnd ℂ (ℓ₂.val (π₂ g w)) := by
    change (hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc).val
      (smoothContragredient π₂ g (b.toSmoothDual hπ₂.1 w)) = _
    rw [← b.toSmoothDual_apply_action, hermitianDualWhittakerFunctional_apply]
  have hfor (g : G) :
      (∫ u : N, f (u.val * g) ∂dn) =
        ℓ₂.val v₂ * equalRankFunction ψ a W W' Φ s g := by
    let c := determinantWeight a g s * W.val g * Φ (lastRow g)
    have hpt (u : N) : f (u.val * g) =
        c * whittakerPairingIntegrand ψ n π₂ b v₂ (π₂ g w) u := by
      have hdet (x : G) : ((T).determinantComplexPower r s x : ℂ) =
          determinantWeight a x s := by
        rw [PadicField.TopologicalData.determinantComplexPower_apply]
        rfl
      have hinner (x : G) : b.rightFunctional w (π₂ x⁻¹ v₂) = b.inner (π₂ x w) v₂ := by
        exact DFunLike.congr_fun (b.dual_rightFunctional x w) v₂
      dsimp only [f, equalRankExchangeMellinKernel]
      rw [hdet, determinantWeight_unipotent_mul, lastRow_unipotent_mul, hinner, map_mul,
        Module.End.mul_apply, ℓ₁.property]
      have hact : π₂ (u.val * g) w = π₂ u.val (π₂ g w) := by rw [map_mul, Module.End.mul_apply]
      have hW : W.val g = ℓ₁.val (π₁ g v₁) := rfl
      simp only [hact, c, whittakerPairingIntegrand, hW]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, hb.integral_eq, equalRankFunction, hW']
    unfold c
    ring
  have he : quotientAverage N dn f =
      fun q => ℓ₂.val v₂ * equalRankIntegrand ψ a W W' Φ s q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => exact hfor g
  rw [he] at hzi hz
  refine ⟨?_, ?_⟩
  · change Integrable (equalRankIntegrand ψ a W W' Φ s) ν
    convert hzi.const_mul (ℓ₂.val v₂)⁻¹ using 1
    funext q
    simp only [← mul_assoc, inv_mul_cancel₀ h₂, one_mul]
  · rw [hz, integral_const_mul]
    rfl

end Langlands.Shahidi
