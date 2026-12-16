import Langlands.Covering.KazhdanPatterson.KPArchMatchingOperator

/-! # Transfer factors on scalar matrices at infinity -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange KTheory NumberField WeilHilbertSymbol GeneralLinear
attribute [local instance] trivialCoefficientAction

section Local
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
local notation "G" => GeneralLinear 2 𝕜
variable {f : GeneralLinear 2 𝕜 → ℂ} (hf : ∀ (k l : Matrix.unitaryGroup (Fin 2) 𝕜) g, f (Unitary.toUnits k * g * Unitary.toUnits l) = f g)

theorem scalar_eq_triangle (a : 𝕜ˣ) : (scalar a : G) = triangle a a 0 := by
  apply Units.ext
  change Matrix.scalar (Fin 2) a.val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, triangle_val]

private theorem excess_scalar (a : 𝕜ˣ) : excess (project (triangle a a 0)) = 0 := by
  rw [excess_triangle, div_self (norm_ne_zero_iff.mpr a.ne_zero), Real.log_one, gap_zero]
  simp

include hf in
theorem radialTransfer_scalar (hn : 0 < n) (a : 𝕜ˣ) :
    radialTransfer n f ((scalar a : G) ^ n) = ((n : ℂ) ^ 2)⁻¹ * f (scalar a) := by
  have hr : Real.log (radius (triangle (a ^ n) (a ^ n) 0)) =
      n * Real.log (radius (triangle a a 0)) := by
    rw [radius_triangle, radius_triangle, Units.val_pow_eq_pow_val, norm_pow, ← mul_pow,
      Real.log_sqrt (by positivity), Real.log_pow, Real.log_sqrt (by positivity)]
    ring
  rw [scalar_eq_triangle, triangle_zero_pow, radialTransfer_eq_powerDensity hn _ _ _ hr,
    eq_profile hf (triangle a a 0), excess_scalar, excess_scalar]
  simpa only [mul_zero, gap_zero, powerJac_zero, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast] using
    powerDensity_gap hn (profile f (Real.log (radius (triangle a a 0)))) (le_refl 0)

include hf in
theorem halfTransfer_scalar (hI : RCLike.I = (0 : 𝕜)) (a : 𝕜ˣ) :
    halfTransfer f ((scalar a : G) ^ 2) = (2 : ℂ)⁻¹ * f (scalar a) := by
  have h4 : Real.sqrt 4 = 2 := by norm_num
  rw [scalar_eq_triangle, triangle_zero_pow, halfTransfer_triangle hI,
    eq_profile hf (triangle a a 0), excess_scalar, radius_triangle,
    div_self (norm_ne_zero_iff.mpr a.ne_zero), Real.log_one, gap_zero, map_zero]
  norm_num [halfProfile, halfWeight, polarLength, h4, Complex.real_smul]

end Local

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "L" => GeneralLinear 2 (placeCompletion K w)
local notation "B" => baseChange K (placeCompletion K w) 2
local notation "X" => GeneralLinear 2 K

theorem scalar_trace_ne (a : Kˣ) : (scalar a : X).val.trace ≠ 0 := by
  change (Matrix.scalar (Fin 2) a.val).trace ≠ 0
  simp [Matrix.scalar_apply, a.ne_zero]

/-- Scalar comparison in the same signed star coordinates as regular matching. -/
def MatchesCenter (T : MatchingOperator v C he) : Prop :=
  ∀ (a : Kˣ) (f : L → ℂ), IsSphericalTest v f →
    T.apply f (kpTraceStarCoordinate C (scalar a) w
      (kpRankTwoTraceSigns he (scalar a) (scalar_trace_ne a) w)) =
    ((n : ℂ) ^ v.mult)⁻¹ * f (B (scalar a))

private theorem map_scalar_image {𝕜 : Type} [RCLike 𝕜]
    (φ : placeCompletion K w →+* 𝕜) (a : Kˣ) :
    ∃ b : 𝕜ˣ, Matrix.GeneralLinearGroup.map φ (B (scalar a)) = scalar b := by
  rw [baseChange, Matrix.GeneralLinearGroup.map_scalar, Matrix.GeneralLinearGroup.map_scalar]
  exact ⟨_, rfl⟩

section Real
variable {h₂ : (primitiveRoots 2 K).Nonempty} {C₂ : KPTraceCoverData h₂ 2 c}
  {he₂ : Even 2} (hv : v.IsReal)

theorem MatchesCenter.of_real (T : MatchingOperator v C₂ he₂)
    (χ : (realProjection C₂ hv).ker →* ℂ) :
    letI := C₂.topology w
    ∀ σ : PolarSection (realProjection C₂ hv),
    (∀ f y, T.apply f y = σ.transfer χ (f ∘ (realLinearIso hv).symm) y) → MatchesCenter T := by
  let := C₂.topology w
  intro σ h a f hf
  obtain ⟨b,hb⟩ := map_scalar_image (v := v) (realPlaceRingEquiv hv).toRingHom a
  let e := realLinearIso hv
  change e (B (scalar a)) = scalar b at hb
  have ht := real_star_transfer C₂ hv (scalar a) (scalar_trace_ne a) χ (f ∘ e.symm) 1 σ
  simp only [map_one, one_mul, inv_one, mul_one] at ht
  rw [h, ht, hv.mult_eq_one, pow_one, Nat.cast_ofNat]
  change halfTransfer (f ∘ e.symm) (e (B (scalar a)) ^ 2) = _
  rw [hb, halfTransfer_scalar (f := f ∘ e.symm) (hf.2.2.1 hv) (by rfl),
    Function.comp_apply, ← hb, e.symm_apply_apply]
end Real

theorem MatchesCenter.of_complex (hv : v.IsComplex) (T : MatchingOperator v C he)
    (χ : (complexProjection C hv).ker →* ℂ)
    (h : ∀ f y, T.apply f y = complexTransfer (complexProjection C hv) (complexLift C hv)
        (complexLift_proj C hv) χ n (f ∘ (complexLinearIso hv).symm) y) : MatchesCenter T := by
  intro a f hf
  obtain ⟨b,hb⟩ := map_scalar_image (v := v)
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toRingHom a
  let e := complexLinearIso hv
  change e (B (scalar a)) = scalar b at hb
  have ht := complex_star_transfer C hv χ (f ∘ e.symm) (scalar a) 1
  simp only [map_one, one_mul, inv_one, mul_one] at ht
  rw [h, kpRankTwoTraceSigns_complex he _ _ hv, ht, hv.mult_eq_two]
  change radialTransfer n (f ∘ e.symm) (e (B (scalar a)) ^ n) = _
  rw [hb, radialTransfer_scalar (f := f ∘ e.symm) (hf.2.2.2 hv) (NeZero.pos n),
    Function.comp_apply, ← hb, e.symm_apply_apply]

end Langlands.KazhdanPatterson.KPArchRadial
