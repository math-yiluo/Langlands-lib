import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions

/-!
# `χ`-weighted orbital integrals on the central quotient of `GL_n(F)`

For a character `χ` of the centre `Z` of `G = GL_n(F)`, a measure `μZ` on `Z`, a measure `μ`
on `G / Z` and a function `h` on `G`, `centralOrbitalIntegral χ μZ μ h γ` is
`∫_{G/Z} ∫_Z χ(z) h(z g γ g⁻¹) dμZ(z) dμ(gZ)`, written at the representative
`Quotient.out q` of `q = gZ`. This module proves that it transforms under the centre by
`χ⁻¹`, is invariant under conjugation, can only be nonzero at `γ` if some central multiple of
a conjugate of `γ` lies in the support of `h`, and, for a test function `h`, is locally
constant near every regular elliptic element.
-/

noncomputable section

open scoped Topology

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Filter
open Langlands.JacquetLanglands

universe u

section Definitions

variable {F : Type u} [Field F] {n : ℕ}

/-- The `χ`-weighted average `y ↦ ∫_Z χ(z) h(z y) dμZ(z)` of a function `h` on `GL_n(F)`
over the centre. -/
def centralAverage [MeasurableSpace (Subgroup.center (GeneralLinear n F))]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) (h : GeneralLinear n F → ℂ)
    (y : GeneralLinear n F) : ℂ :=
  ∫ z, (χ z : ℂ) * h (z.val * y) ∂μZ

/-- The `χ`-weighted orbital integral
`γ ↦ ∫_{G/Z} ∫_Z χ(z) h(z g γ g⁻¹) dμZ(z) dμ(gZ)`, written at the representatives
`Quotient.out q`. -/
def centralOrbitalIntegral [MeasurableSpace (Subgroup.center (GeneralLinear n F))]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μZ : Measure (Subgroup.center (GeneralLinear n F)))
    (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    (h : GeneralLinear n F → ℂ) (γ : GeneralLinear n F) : ℂ :=
  ∫ q, centralAverage χ μZ h (Quotient.out q * γ * (Quotient.out q)⁻¹) ∂μ

end Definitions

section Algebraic

variable {F : Type u} [Field F] {n : ℕ}

local notation "G" => GeneralLinear n F
local notation "Z" => Subgroup.center (GeneralLinear n F)

variable [MeasurableSpace (Subgroup.center (GeneralLinear n F))]

/-- Translating the argument of the central average by a central element multiplies it by
`χ(z₀)⁻¹`. -/
theorem centralAverage_center_mul [MeasurableMul Z] (χ : Z →* ℂˣ) (μZ : Measure Z)
    [μZ.IsMulLeftInvariant] (h : G → ℂ) (z₀ : Z) (y : G) :
    centralAverage χ μZ h (z₀.val * y) = (χ z₀ : ℂ)⁻¹ * centralAverage χ μZ h y := by
  unfold centralAverage
  rw [← integral_const_mul]
  calc
    (∫ z, (χ z : ℂ) * h (z.val * (z₀.val * y)) ∂μZ) =
        ∫ z, (fun w : Z => (χ z₀ : ℂ)⁻¹ * ((χ w : ℂ) * h (w.val * y))) (z₀ * z) ∂μZ := by
      congr 1
      funext z
      have hcomm : z.val * z₀.val = z₀.val * z.val := Subgroup.mem_center_iff.mp z₀.2 z.val
      simp only [map_mul, Units.val_mul, Subgroup.coe_mul]
      rw [← mul_assoc z.val, hcomm, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    _ = ∫ w, (χ z₀ : ℂ)⁻¹ * ((χ w : ℂ) * h (w.val * y)) ∂μZ :=
      integral_mul_left_eq_self (μ := μZ)
        (fun w : Subgroup.center (GeneralLinear n F) => (χ z₀ : ℂ)⁻¹ * ((χ w : ℂ) * h (w.val * y))) z₀

/-- The central average is invariant under two-sided translation by any subgroup under which
`h` is bi-invariant. -/
theorem centralAverage_biInvariant (χ : Z →* ℂˣ) (μZ : Measure Z) {h : G → ℂ}
    {K : Subgroup G} (hK : HarishChandraSchwartz.IsBiInvariant K h) {k₁ k₂ : G}
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (y : G) :
    centralAverage χ μZ h (k₁ * y * k₂) = centralAverage χ μZ h y := by
  unfold centralAverage
  congr 1
  funext z
  have hcomm : k₁ * z.val = z.val * k₁ := Subgroup.mem_center_iff.mp z.2 k₁
  rw [← mul_assoc, ← mul_assoc, ← hcomm, mul_assoc k₁, hK k₁ hk₁ k₂ hk₂]

/-- If the central average does not vanish at `y`, then `h` does not vanish at some central
multiple of `y`. -/
theorem exists_ne_zero_of_centralAverage_ne_zero (χ : Z →* ℂˣ) (μZ : Measure Z) {h : G → ℂ}
    {y : G} (hy : centralAverage χ μZ h y ≠ 0) : ∃ z : Z, h (z.val * y) ≠ 0 := by
  by_contra! hzero
  apply hy
  unfold centralAverage
  simp only [hzero, mul_zero, integral_zero]

variable [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]

omit [MeasurableSpace (Subgroup.center (GeneralLinear n F))]
  [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))] in
/-- The conjugate `g γ g⁻¹` only depends on the class of `g` modulo the centre. -/
theorem out_mk_conj (g γ : G) :
    Quotient.out (QuotientGroup.mk g : G ⧸ Z) * γ * (Quotient.out (QuotientGroup.mk g : G ⧸ Z))⁻¹ =
      g * γ * g⁻¹ := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
  rw [hz, _root_.mul_inv_rev, mul_assoc g (z : G) γ, (Subgroup.mem_center_iff.mp z.2 γ).symm]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The `χ`-weighted orbital integral transforms under the centre by `χ⁻¹`. -/
theorem centralOrbitalIntegral_center_mul [MeasurableMul Z] (χ : Z →* ℂˣ) (μZ : Measure Z)
    [μZ.IsMulLeftInvariant] (μ : Measure (G ⧸ Z)) (h : G → ℂ) (z₀ : Z) (γ : G) :
    centralOrbitalIntegral χ μZ μ h (z₀.val * γ) =
      (χ z₀ : ℂ)⁻¹ * centralOrbitalIntegral χ μZ μ h γ := by
  unfold centralOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  have hc : Quotient.out q * (z₀.val * γ) * (Quotient.out q)⁻¹ =
      z₀.val * (Quotient.out q * γ * (Quotient.out q)⁻¹) := by
    have hcomm : Quotient.out q * z₀.val = z₀.val * Quotient.out q :=
      Subgroup.mem_center_iff.mp z₀.2 _
    rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
  rw [hc, centralAverage_center_mul]

/-- The `χ`-weighted orbital integral is invariant under conjugation, for a right-invariant
measure on `G / Z`. -/
theorem centralOrbitalIntegral_conj [MeasurableMul (G ⧸ Z)] (χ : Z →* ℂˣ) (μZ : Measure Z)
    (μ : Measure (G ⧸ Z)) [μ.IsMulRightInvariant] (h : G → ℂ) (a γ : G) :
    centralOrbitalIntegral χ μZ μ h (a * γ * a⁻¹) = centralOrbitalIntegral χ μZ μ h γ := by
  unfold centralOrbitalIntegral
  let Φ : G ⧸ Z → ℂ := fun q =>
    centralAverage χ μZ h (Quotient.out q * γ * (Quotient.out q)⁻¹)
  have hΦ (q : G ⧸ Z) :
      centralAverage χ μZ h (Quotient.out q * (a * γ * a⁻¹) * (Quotient.out q)⁻¹) =
        Φ (q * QuotientGroup.mk a) := by
    have hq : q * QuotientGroup.mk a = QuotientGroup.mk (Quotient.out q * a) := by
      rw [QuotientGroup.mk_mul]
      congr 1
      exact (QuotientGroup.out_eq' q).symm
    change _ = centralAverage χ μZ h
      (Quotient.out (q * QuotientGroup.mk a) * γ * (Quotient.out (q * QuotientGroup.mk a))⁻¹)
    rw [hq, out_mk_conj]
    congr 1
    group
  simp only [hΦ]
  exact integral_mul_right_eq_self Φ (QuotientGroup.mk a)

/-- If the `χ`-weighted orbital integral does not vanish at `γ`, then `h` does not vanish at
some central multiple of a conjugate of `γ`. -/
theorem exists_ne_zero_of_centralOrbitalIntegral_ne_zero (χ : Z →* ℂˣ) (μZ : Measure Z)
    (μ : Measure (G ⧸ Z)) {h : G → ℂ} {γ : G} (hγ : centralOrbitalIntegral χ μZ μ h γ ≠ 0) :
    ∃ (z : Z) (x : G), h (z.val * (x * γ * x⁻¹)) ≠ 0 := by
  by_contra! hzero
  apply hγ
  unfold centralOrbitalIntegral
  have hint (q : G ⧸ Z) :
      centralAverage χ μZ h (Quotient.out q * γ * (Quotient.out q)⁻¹) = 0 := by
    by_contra hq
    obtain ⟨z, hz⟩ := exists_ne_zero_of_centralAverage_ne_zero χ μZ hq
    exact hz (hzero z _)
  simp only [hint, integral_zero]

end Algebraic

section LocalConstancy

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

local notation "G" => GeneralLinear n F
local notation "Z" => Subgroup.center (GeneralLinear n F)

/-- Some central multiple of every element of `GL_n(F)` lies in the determinant window
`0 ≤ ord(det g) < n`. -/
theorem exists_scalar_mul_mem_degreeWindow (hn : 0 < n) (γ : G) :
    ∃ t : Fˣ, GeneralLinear.scalar t * γ ∈ degreeWindow (determinantOrder F n) n 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hn' (determinantOrder F n γ).toAdd 0
  obtain ⟨ϖ, hϖ⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨ϖ ^ m, ?_⟩
  have hdeg := determinantOrder_scalar_mul F n (ϖ ^ m) γ
  rw [map_zpow (Plancherel.fieldOrderUnits F), hϖ, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at hdeg
  change 0 ≤ _ ∧ _ < 0 + (n : ℤ)
  rw [hdeg]
  obtain ⟨h0, h1⟩ := hm
  rw [smul_eq_mul] at h0 h1
  constructor <;> linarith

/-- For a test function `h` and a left-invariant measure on the centre, the `χ`-weighted
orbital integral over `G / Z` (with its Borel σ-algebra and a Haar measure) is constant near
every regular elliptic element. -/
theorem centralOrbitalIntegral_eventually_eq [CharZero F] (hn : 0 < n) [MeasurableSpace Z]
    [MeasurableMul Z] (χ : Z →* ℂˣ) (μZ : Measure Z) [μZ.IsMulLeftInvariant]
    [mQ : MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))
    [μ.IsHaarMeasure] (h : SchwartzBruhat G) {γ₀ : G} (hγ₀ : IsRegularElliptic γ₀) :
    ∀ᶠ x in 𝓝 γ₀, centralOrbitalIntegral χ μZ μ h x = centralOrbitalIntegral χ μZ μ h γ₀ := by
  classical
  obtain rfl : mQ = centralQuotientMeasurableSpace F n := BorelSpace.measurable_eq
  let _ : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  -- The kernel of the determinant order is an open subgroup.
  let K₀ : OpenSubgroup G :=
    { toSubgroup := (determinantOrder F n).ker
      isOpen' := by
        change IsOpen ((determinantOrder F n).ker : Set G)
        have he : ((determinantOrder F n).ker : Set G) =
            (fun g => (determinantOrder F n g).toAdd) ⁻¹' {0} := by
          ext g
          simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage,
            Set.mem_singleton_iff, toAdd_eq_zero]
        rw [he]
        exact (isOpen_discrete _).preimage (continuous_determinantOrder_toAdd F n) }
  obtain ⟨K, hKK₀, hK⟩ := HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat h K₀
  have hKdet (k : G) (hk : k ∈ K.toSubgroup) : determinantOrder F n k = 1 := hKK₀ hk
  let W : Set G := degreeWindow (determinantOrder F n) n 0
  have hWopen : IsOpen W := isOpen_degreeWindow_determinantOrder F n 0
  have hWconj (g x : G) : g * x * g⁻¹ ∈ W ↔ x ∈ W := by
    have he : determinantOrder F n (g * x * g⁻¹) = determinantOrder F n x := by
      rw [map_mul, map_mul, map_inv, mul_comm (determinantOrder F n g), mul_assoc,
        mul_inv_cancel, mul_one]
    change _ ∈ degreeWindow _ _ _ ↔ _ ∈ degreeWindow _ _ _
    simp only [degreeWindow, Set.mem_ofPred_eq, he]
  -- Shift `γ₀` into the window.
  obtain ⟨t, ht⟩ := exists_scalar_mul_mem_degreeWindow hn γ₀
  let γ₁ := GeneralLinear.scalar t * γ₀
  have hγ₁ : IsRegularElliptic γ₁ := isRegularElliptic_center_mul hγ₀ (GeneralLinear.scalarToCenter t)
  have hLC := ellipticHeckeOrbitalLocalConstancy F n hn
  obtain ⟨U, hU, hγ₁U, hconst⟩ := hLC μ γ₁ hγ₁ K.1 K.2
  -- The cut-off of the central average to the window.
  let I : G → ℂ := centralAverage χ μZ h
  let f : G → ℂ := W.indicator I
  have hfK : HarishChandraSchwartz.IsBiInvariant K.1.toSubgroup f := by
    intro k₁ hk₁ k₂ hk₂ g
    have hmem : k₁ * g * k₂ ∈ W ↔ g ∈ W := by
      have he : determinantOrder F n (k₁ * g * k₂) = determinantOrder F n g := by
        rw [map_mul, map_mul, hKdet k₁ hk₁, hKdet k₂ hk₂, one_mul, mul_one]
      change _ ∈ degreeWindow _ _ _ ↔ _ ∈ degreeWindow _ _ _
      simp only [degreeWindow, Set.mem_ofPred_eq, he]
    simp only [f, Set.indicator_apply, hmem]
    split_ifs
    · exact centralAverage_biInvariant χ μZ hK hk₁ hk₂ g
    · rfl
  have hfc : HasCompactSupport f := by
    have hC : IsCompact (tsupport (h : G → ℂ)) := SchwartzBruhat.hasCompactSupport h
    obtain ⟨B, hB, hBC⟩ := exists_isCompact_scalar_of_mem_window F n hn hC
    let S : Set G := (fun p : Fˣ × G => GeneralLinear.scalar p.1 * p.2) '' (B ×ˢ tsupport h)
    have hS : IsCompact S := (hB.prod hC).image
      ((GeneralLinear.scalarContinuous.continuous.comp continuous_fst).mul continuous_snd)
    refine HasCompactSupport.intro hS fun y hy => ?_
    by_contra hfy
    have hyW : y ∈ W := by
      by_contra hyW
      exact hfy (Set.indicator_of_notMem hyW I)
    have hIy : I y ≠ 0 := by
      rwa [show f y = I y from Set.indicator_of_mem hyW I] at hfy
    obtain ⟨z, hz⟩ := exists_ne_zero_of_centralAverage_ne_zero χ μZ hIy
    obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.2
    have hc : z.val * y ∈ tsupport (h : G → ℂ) := subset_tsupport _ hz
    have hy' : GeneralLinear.scalar a⁻¹ * (z.val * y) = y := by
      rw [← ha, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have haB : a⁻¹ ∈ B := hBC a⁻¹ _ hc (by rw [hy']; exact hyW)
    exact hy ⟨(a⁻¹, z.val * y), ⟨haB, hc⟩, hy'⟩
  have horb (x : G) (hx : x ∈ W) : centralOrbitalIntegral χ μZ μ h x =
      ∫ q, f (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μ := by
    unfold centralOrbitalIntegral
    congr 1
    funext q
    exact (Set.indicator_of_mem ((hWconj _ x).mpr hx) I).symm
  have hshift (y : G) : centralOrbitalIntegral χ μZ μ h y =
      (χ (GeneralLinear.scalarToCenter t) : ℂ) *
        centralOrbitalIntegral χ μZ μ h (GeneralLinear.scalar t * y) := by
    rw [show GeneralLinear.scalar t * y = (GeneralLinear.scalarToCenter t).val * y from rfl,
      centralOrbitalIntegral_center_mul, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  have hmem : (fun x : G => GeneralLinear.scalar t * x) ⁻¹' (U ∩ W) ∈ 𝓝 γ₀ :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      ((hU.inter hWopen).mem_nhds ⟨hγ₁U, ht⟩)
  filter_upwards [hmem] with x hx
  rw [hshift x, hshift γ₀, horb _ hx.2, horb _ ht, hconst f hfK hfc _ hx.1]

end LocalConstancy

end Langlands.BaseChange
