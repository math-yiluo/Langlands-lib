import Langlands.Representation.Whittaker.Iwasawa
import Langlands.LocalField.ResidueNormalization

/-! # Positive spherical functions from Iwasawa exponents -/

noncomputable section

open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.PositiveSpherical

open Iwasawa Conductor

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- An element of order one is a uniformizing element of the canonical valuation. -/
theorem isUniformizingElement_of_ord_eq_one {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    IsUniformizingElement (ValuativeRel.valuation F) π := by
  let v := FML.normalizedMultiplicativeValuation F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hπ0 : (π : F) ≠ 0 := π.ne_zero
  have hπv : v π = WithZero.exp (-1) := by
    have h := hπ
    rw [FML.ord_of_ne_zero F hπ0] at h
    change ((-WithZero.log (v π) : ℤ) : WithTop ℤ) = (1 : WithTop ℤ) at h
    have hlog : WithZero.log (v π) = -1 := by
      norm_cast at h
      omega
    rw [← WithZero.exp_log (v.ne_zero_iff.mpr hπ0), hlog]
  constructor
  · change ValuativeRel.valuation F π < 1
    apply e.strictMono.lt_iff_lt.mp
    rw [map_one]
    change v π < 1
    rw [hπv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  · intro x hx
    refine ⟨-WithZero.log (v x), ?_⟩
    apply e.injective
    rw [map_zpow₀]
    change v x = v π ^ (-WithZero.log (v x))
    rw [hπv, ← WithZero.exp_zsmul]
    simpa using (WithZero.exp_log (v.ne_zero_iff.mpr hx)).symm

variable (F) in
/-- The maximal compact subgroup `GL_{m+1}(𝒪)`, in the form used by the Iwasawa exponent. -/
abbrev maximalCompact (m : ℕ) : Subgroup (GeneralLinear (m + 1) F) :=
  integralSubgroup (ValuativeRel.valuation F).integer m

theorem isOpen_maximalCompact (m : ℕ) : IsOpen (maximalCompact F m : Set (GeneralLinear (m + 1) F)) :=
  isOpen_integralSubgroup _ m (Valuation.isOpen_integer (v := ValuativeRel.valuation F))

variable {m : ℕ} {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

/-- The Iwasawa exponent `λ` of `g = u ϖ^λ k`, for the uniformizer `π`. -/
abbrev iwasawaExponent (g : GeneralLinear (m + 1) F) : Fin (m + 1) → ℤ :=
  exponent (isUniformizingElement_of_ord_eq_one hπ) g

theorem iwasawaExponent_mul_integral (g : GeneralLinear (m + 1) F) {k : GeneralLinear (m + 1) F}
    (hk : k ∈ maximalCompact F m) : iwasawaExponent hπ (g * k) = iwasawaExponent hπ g :=
  exponent_mul_integral _ g hk

theorem iwasawaExponent_unipotent_mul (g : GeneralLinear (m + 1) F) {u : GeneralLinear (m + 1) F}
    (hu : u ∈ upperUnipotent (m + 1) F) : iwasawaExponent hπ (u * g) = iwasawaExponent hπ g :=
  exponent_unipotent_mul _ g hu

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torus_add (lam lam' : Fin (m + 1) → ℤ) :
    torus π (lam + lam') = torus π lam * torus π lam' := by
  rw [torus, torus, torus, ← map_mul]
  congr 1
  funext i
  simp [zpow_add]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem torus_zero : torus π (0 : Fin (m + 1) → ℤ) = 1 := by
  rw [torus, ← map_one diagonalUnits]
  congr 1
  funext i
  simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by a diagonal matrix preserves the upper unipotent group. -/
theorem diagonalUnits_conj_mem_upperUnipotent (d : Fin (m + 1) → Fˣ) {u : GeneralLinear (m + 1) F}
    (hu : u ∈ upperUnipotent (m + 1) F) :
    diagonalUnits d * u * (diagonalUnits d)⁻¹ ∈ upperUnipotent (m + 1) F := by
  have hinv : (diagonalUnits d)⁻¹ = diagonalUnits d⁻¹ := (map_inv diagonalUnits d).symm
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (diagonalUnits d * u * (diagonalUnits d)⁻¹) i j = 0
    rw [hinv, diagonalUnits_mul_mul_apply, hu.1 hij, mul_zero, zero_mul]
  · change (diagonalUnits d * u * (diagonalUnits d)⁻¹) i i = 1
    rw [hinv, diagonalUnits_mul_mul_apply, hu.2 i, mul_one, Pi.inv_apply, Units.mul_inv]

theorem iwasawaExponent_torus_mul (lam : Fin (m + 1) → ℤ) (g : GeneralLinear (m + 1) F) :
    iwasawaExponent hπ (torus π lam * g) = lam + iwasawaExponent hπ g := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent hϖ g
  apply exponent_eq hϖ (diagonalUnits_conj_mem_upperUnipotent (fun i => π ^ lam i) hu) hk
  rw [torus_add]
  conv_lhs => rw [hg]
  change torus π lam * (u * torus π (exponent hϖ g) * k) =
    torus π lam * u * (torus π lam)⁻¹ * (torus π lam * torus π (exponent hϖ g)) * k
  group

theorem iwasawaExponent_torus (lam : Fin (m + 1) → ℤ) : iwasawaExponent hπ (torus π lam) = lam :=
  exponent_torus _ lam

theorem iwasawaExponent_one : iwasawaExponent hπ (1 : GeneralLinear (m + 1) F) = 0 := by
  have h := iwasawaExponent_torus hπ (0 : Fin (m + 1) → ℤ)
  rwa [torus_zero] at h

/-- Characters of the exponent lattice with positive real values. -/
abbrev ExponentCharacter (m : ℕ) := Multiplicative (Fin (m + 1) → ℤ) →* ℝ≥0ˣ

/-- The positive spherical function `u ϖ^λ k ↦ χ(λ)`. -/
def spherical (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) : ℝ≥0∞ :=
  ((χ (Multiplicative.ofAdd (iwasawaExponent hπ g)) : ℝ≥0) : ℝ≥0∞)

theorem spherical_ne_zero (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) :
    spherical hπ χ g ≠ 0 := by
  rw [spherical, ENNReal.coe_ne_zero]
  exact (χ _).ne_zero

theorem spherical_ne_top (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F) :
    spherical hπ χ g ≠ ⊤ :=
  ENNReal.coe_ne_top

theorem spherical_mul_integral (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F)
    {k : GeneralLinear (m + 1) F} (hk : k ∈ maximalCompact F m) :
    spherical hπ χ (g * k) = spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_mul_integral hπ g hk]

theorem spherical_unipotent_mul (χ : ExponentCharacter m) (g : GeneralLinear (m + 1) F)
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    spherical hπ χ (u * g) = spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_unipotent_mul hπ g hu]

theorem spherical_torus_mul (χ : ExponentCharacter m) (lam : Fin (m + 1) → ℤ)
    (g : GeneralLinear (m + 1) F) :
    spherical hπ χ (torus π lam * g) =
      ((χ (Multiplicative.ofAdd lam) : ℝ≥0) : ℝ≥0∞) * spherical hπ χ g := by
  rw [spherical, spherical, iwasawaExponent_torus_mul, ofAdd_add, map_mul, Units.val_mul,
    ENNReal.coe_mul]

theorem spherical_torus (χ : ExponentCharacter m) (lam : Fin (m + 1) → ℤ) :
    spherical hπ χ (torus π lam) = ((χ (Multiplicative.ofAdd lam) : ℝ≥0) : ℝ≥0∞) := by
  rw [spherical, iwasawaExponent_torus]

theorem spherical_one (χ : ExponentCharacter m) : spherical hπ χ 1 = 1 := by
  rw [spherical, iwasawaExponent_one, ofAdd_zero, map_one, Units.val_one, ENNReal.coe_one]

/-- The spherical function is locally constant, hence continuous. -/
theorem continuous_spherical (χ : ExponentCharacter m) : Continuous (spherical hπ χ) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hopen : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (maximalCompact F m : Set (GeneralLinear (m + 1) F))) :=
    (isOpen_maximalCompact (F := F) m).preimage (continuous_const.mul continuous_id)
  have hmem : g ∈ (fun x => g⁻¹ * x) ⁻¹' (maximalCompact F m : Set (GeneralLinear (m + 1) F)) := by
    change g⁻¹ * g ∈ maximalCompact F m
    rw [inv_mul_cancel]
    exact one_mem _
  refine ContinuousAt.congr (f := fun _ => spherical hπ χ g) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with x hx
  have hx' : x = g * (g⁻¹ * x) := by group
  rw [hx', spherical_mul_integral hπ χ g hx]

/-- A function that is left invariant under the upper unipotent group, right invariant under
`GL_{m+1}(𝒪)`, and covariant for `χ` under the diagonal powers of `π` is a multiple of the
spherical function of `χ`. -/
theorem eq_mul_spherical {χ : ExponentCharacter m} {φ : GeneralLinear (m + 1) F → ℝ≥0∞}
    (hU : ∀ u ∈ upperUnipotent (m + 1) F, ∀ g, φ (u * g) = φ g)
    (hK : ∀ g, ∀ k ∈ maximalCompact F m, φ (g * k) = φ g)
    (hT : ∀ lam g, φ (torus π lam * g) = ((χ (Multiplicative.ofAdd lam) : ℝ≥0) : ℝ≥0∞) * φ g)
    (g : GeneralLinear (m + 1) F) : φ g = φ 1 * spherical hπ χ g := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  obtain ⟨u, hu, k, hk, hg⟩ := exists_eq_exponent hϖ g
  have hs : spherical hπ χ g = ((χ (Multiplicative.ofAdd (exponent hϖ g)) : ℝ≥0) : ℝ≥0∞) := rfl
  have h1 : φ g = φ (torus π (exponent hϖ g) * 1) := by
    conv_lhs => rw [hg]
    rw [hK _ k hk, hU u hu, mul_one]
  rw [hs, h1, hT, mul_comm]

end Langlands.GeneralLinear.PositiveSpherical
