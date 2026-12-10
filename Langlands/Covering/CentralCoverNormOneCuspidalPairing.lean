import Langlands.Covering.CentralCoverNormOneQuotientMeasure
import Langlands.Covering.CentralCoverFixedProfileConstantTerm

/-! # Rapidly decreasing norm-one pairings on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped Classical CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "H" => coverNormOneSubgroup π
local notation "Γ̃" => MonoidHom.range (coverNormOneRationalLift hσ)
local notation "Q" => CoverNormOneRationalQuotient hσ
local notation "ν" => coverNormOneQuotientMeasure hπ hσ

/-- Restriction to selected norm-one quotient representatives. On rational-invariant
functions this is the descent of the restriction to the norm-one group. -/
def coverNormOneRationalRestriction (f : E → ℂ) (x : Q) : ℂ :=
  f (Quotient.out x : H).val

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem coverNormOneRationalRestriction_eq_lift {f : E → ℂ}
    (hf : IsLeftInvariantUnder σ.range f) :
    coverNormOneRationalRestriction hσ f =
      LeftCosetSpace.lift Γ̃ (fun m : H => f m.val) (by
        rintro ⟨_, q, rfl⟩ m
        exact hf _ ⟨rationalNormOneSubgroupInclusion F G q, rfl⟩ m.val) := by
  let lifted := LeftCosetSpace.lift Γ̃ (fun m : H => f m.val) (by
    rintro ⟨_, q, rfl⟩ m
    exact hf _ ⟨rationalNormOneSubgroupInclusion F G q, rfl⟩ m.val)
  funext x
  change lifted (LeftCosetSpace.mk Γ̃ (Quotient.out x)) = lifted x
  exact congrArg lifted (Quotient.out_eq x)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coverNormOneRationalRestriction_mk {f : E → ℂ}
    (hf : IsLeftInvariantUnder σ.range f) (x : H) :
    coverNormOneRationalRestriction hσ f (LeftCosetSpace.mk Γ̃ x) = f x.val := by
  rw [coverNormOneRationalRestriction_eq_lift hσ hf, LeftCosetSpace.lift_mk]

/-- The norm-one pairing integrand for a right translate of the first function. -/
def coverNormOnePairingIntegrand (f ψ : E → ℂ) (a : E) (x : Q) : ℂ :=
  coverNormOneRationalRestriction hσ (fun y => f (y * a)) x *
    starRingEnd ℂ (coverNormOneRationalRestriction hσ ψ x)

local notation "pair" => coverNormOnePairingIntegrand hσ

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coverNormOnePairingIntegrand_mk {f ψ : E → ℂ}
    (hf : IsLeftInvariantUnder σ.range f) (hψ : IsLeftInvariantUnder σ.range ψ) (a : E) (x : H) :
    pair f ψ a (LeftCosetSpace.mk Γ̃ x) = f (x.val * a) * starRingEnd ℂ (ψ x.val) := by
  have hf' : IsLeftInvariantUnder σ.range (fun y => f (y * a)) :=
    fun y hy z => by
      change f ((y * z) * a) = f (z * a)
      rw [mul_assoc, hf y hy]
  simp only [coverNormOnePairingIntegrand, coverNormOneRationalRestriction_mk hσ hf',
    coverNormOneRationalRestriction_mk hσ hψ]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem continuous_coverNormOnePairingIntegrand {f ψ : E → ℂ}
    (hf : Continuous f) (hψ : Continuous ψ)
    (hfInv : IsLeftInvariantUnder σ.range f) (hψInv : IsLeftInvariantUnder σ.range ψ) :
    Continuous (fun p : Q × E => pair f ψ p.2 p.1) := by
  rw [← ((LeftCosetSpace.isOpenQuotientMap_mk Γ̃).prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  exact ((hf.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
    (Complex.continuous_conj.comp (hψ.comp (continuous_subtype_val.comp continuous_fst)))).congr
    (fun p => (coverNormOnePairingIntegrand_mk hσ hfInv hψInv p.2 p.1).symm)

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)

local notation "height" => adelicHeight F G rho

include hπ hN in
omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
/-- On a compact set of right translates, the pairing integrand is bounded by the
height bound of the input times a constant depending on the test and the exponent. -/
theorem exists_bound_coverNormOnePairingIntegrand
    (S : Set E)
    (hS : ∀ x : H, ∃ q : rationalNormOneSubgroup F G, (coverNormOneRationalLift hσ q * x).val ∈ S)
    {ψ : E → ℂ} (hψ : IsLeftInvariantUnder σ.range ψ)
    (hDecay : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖ψ x‖ * height (π x) ^ m ≤ C)
    {T : Set E} (hT : IsCompact T) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : E → ℂ), IsLeftInvariantUnder σ.range f →
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C * height (π x) ^ r) →
        ∀ x : Q, ∀ a ∈ T, ‖pair f ψ a x‖ ≤ C * B := by
  obtain ⟨m, hm⟩ := exists_nat_ge r
  obtain ⟨Cψ, hCψ, hDec⟩ := hDecay m
  obtain ⟨D₀, hD₀⟩ :=
    (hT.image ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous)).bddAbove
  let D := max 1 D₀
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hH (x : E) : 1 ≤ height (π x) := one_le_adelicHeight F G rho hN _
  have hH₀ (x : E) : 0 ≤ height (π x) := zero_le_one.trans (hH x)
  refine ⟨D ^ r * Cψ, mul_nonneg (Real.rpow_nonneg hD _) hCψ, fun f hf C hC hBd x a ha => ?_⟩
  obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Γ̃ x
  obtain ⟨q, hq⟩ := hS y
  let z : H := coverNormOneRationalLift hσ q * y
  have hz : LeftCosetSpace.mk Γ̃ z = LeftCosetSpace.mk Γ̃ y :=
    LeftCosetSpace.mk_subgroup_mul Γ̃ ⟨_, ⟨q, rfl⟩⟩ y
  have hHa : height (π a) ≤ D := (hD₀ ⟨a, ha, rfl⟩).trans (le_max_right _ _)
  have hHza : height (π (z.val * a)) ≤ D * height (π z.val) := by
    rw [map_mul, mul_comm D]
    exact (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_left hHa (hH₀ z.val))
  have hPow : height (π z.val) ^ r ≤ height (π z.val) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hH z.val) hm
  rw [← hz, coverNormOnePairingIntegrand_mk hσ hf hψ, norm_mul, Complex.norm_conj]
  calc
    ‖f (z.val * a)‖ * ‖ψ z.val‖ ≤ C * height (π (z.val * a)) ^ r * ‖ψ z.val‖ :=
      mul_le_mul_of_nonneg_right (hBd _) (norm_nonneg _)
    _ ≤ C * (D * height (π z.val)) ^ r * ‖ψ z.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hH₀ _) hHza hr) hC) (norm_nonneg _)
    _ = C * (D ^ r * (‖ψ z.val‖ * height (π z.val) ^ r)) := by
      rw [Real.mul_rpow hD (hH₀ z.val)]
      ring
    _ ≤ C * (D ^ r * (‖ψ z.val‖ * height (π z.val) ^ m)) := by gcongr
    _ ≤ C * (D ^ r * Cψ) := by gcongr; exact hDec z.val hq

/-- Rapid decay of the test on norm-one orbit representatives justifies exchanging
the norm-one pairing integral with compact right convolution. -/
def CoverNormOneCuspidalPairingStatement : Prop :=
  IsConnectedReductive G → 0 < N →
  ∀ (S : Set E),
    (∀ x : H, ∃ q : rationalNormOneSubgroup F G, (coverNormOneRationalLift hσ q * x).val ∈ S) →
    ∀ (f ψ h : E → ℂ), Continuous f → Continuous ψ → Continuous h → HasCompactSupport h →
      IsLeftInvariantUnder σ.range f → IsLeftInvariantUnder σ.range ψ →
      HasModerateGrowth rho π f →
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖ψ x‖ * height (π x) ^ m ≤ C) →
      Integrable (pair (coverRightConvolution hπ h f) ψ 1) ν ∧
      (∫ x, pair (coverRightConvolution hπ h f) ψ 1 x ∂ν) =
        ∫ a, h a * (∫ x, pair f ψ a x ∂ν) ∂coverHaarMeasure hπ

theorem coverNormOneCuspidalPairing_rightConvolution :
    CoverNormOneCuspidalPairingStatement hπ hσ rho := by
  intro hG hN S hS f ψ h hf hψ hh hSupp hfInv hψInv hGrow hDecay
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := borelSpace_coverNormOneRationalQuotient hπ hσ
  let := (coverNormOneQuotientMeasure_spec (π := π) (σ := σ) hπ hσ).2.2 hG
  let := isHaarMeasure_coverHaarMeasure hπ
  let measure := coverHaarMeasure hπ
  obtain ⟨C, r, hC, hr, hBd⟩ := (coverModerateGrowth_iff_heightBound (π := π) rho hN f).mp hGrow
  obtain ⟨B, hB, hbound⟩ := exists_bound_coverNormOnePairingIntegrand hπ hσ rho hN
    S hS hψInv hDecay hSupp.isCompact hr
  let I (p : Q × E) := h p.2 * pair f ψ p.2 p.1
  have hI : Continuous I :=
    (hh.comp continuous_snd).mul (continuous_coverNormOnePairingIntegrand hσ hf hψ hfInv hψInv)
  have hhInt : Integrable (fun a : E => ‖h a‖) measure :=
    hh.norm.integrable_of_hasCompactSupport hSupp.norm
  have hInt : Integrable I ((ν).prod measure) := by
    apply ((hhInt.const_mul (C * B)).comp_snd ν).mono' hI.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun p => ?_
    change ‖h p.2 * pair f ψ p.2 p.1‖ ≤ C * B * ‖h p.2‖
    by_cases ha : p.2 ∈ tsupport h
    · rw [norm_mul, mul_comm (C * B)]
      exact mul_le_mul_of_nonneg_left (hbound f hfInv C hC.le hBd p.1 p.2 ha) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport ha]
  have hx (x : Q) : pair (coverRightConvolution hπ h f) ψ 1 x = ∫ a, I (x, a) ∂measure := by
    change (∫ a, h a * f ((Quotient.out x : H).val * 1 * a) ∂measure) *
      starRingEnd ℂ (ψ (Quotient.out x : H).val) = _
    simp only [I, coverNormOnePairingIntegrand, coverNormOneRationalRestriction,
      mul_one, ← mul_assoc, integral_mul_const]
  refine ⟨hInt.integral_prod_left.congr (Filter.Eventually.of_forall fun x => (hx x).symm), ?_⟩
  simp_rw [hx]
  rw [integral_integral_swap hInt]
  simp only [I, integral_const_mul]
  rfl

end Langlands.Covering.CentralCover
