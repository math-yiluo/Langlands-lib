import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergLine

/-! # The plane and the center of a multipliable Weil action -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Archimedean Langlands.LocalFactor.Archimedean ArchimedeanFactors
open Langlands.Weil.Archimedean

/-- A nonzero alternating bracket from the induced plane to the central line,
expressed in the two induction coordinates and a coordinate on the line. -/
structure WeilBracket (χ : ComplexCharacterData) (η : RealCharacterData) where
  form : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ
  alternating : ∀ v, form v v = 0
  nonzero : form (1, 0) (0, 1) ≠ 0
  equivariant : ∀ (g : RealWeil) (v w : ℂ × ℂ),
    form (χ.realInducedRepresentation.val.representation g v)
      (χ.realInducedRepresentation.val.representation g w) =
      η.representation.val.representation g (form v w)

namespace WeilBracket

variable {χ : ComplexCharacterData} {η : RealCharacterData} (B : WeilBracket χ η)

include B in
theorem sign : (η.character (-1) : ℂ) = -(χ.character (-1) : ℂ) := by
  have h := B.equivariant RealWeil.j (1, 0) (0, 1)
  rw [χ.realInducedRepresentation_j, χ.realInducedRepresentation_j,
    η.representation_apply, ← η.character_eq, RealWeil.abelianCoordinate_j] at h
  have hs : B.form (0, 1) (1, 0) = - B.form (1, 0) (0, 1) := by
    have ha := B.alternating ((1, 0) + (0, 1))
    simp only [map_add, LinearMap.add_apply, B.alternating, zero_add, add_zero] at ha
    apply eq_neg_of_add_eq_zero_left
    exact ha
  apply mul_right_cancel₀ B.nonzero
  rw [← h]
  have he (c : ℂ) : ((0, c) : ℂ × ℂ) = c • ((0, 1) : ℂ × ℂ) := by simp
  simp only [mul_one, mul_zero, he (χ.character (-1) : ℂ), map_smul,
    LinearMap.smul_apply, hs, smul_eq_mul, neg_mul, mul_neg]

include B in
theorem even : Even (χ.weight + 1 - (η.parity.val : ℤ)) := by
  have h := B.sign
  rw [η.character_eq, χ.character_eq] at h
  simp at h
  have hp : (-1 : ℂ) ^ (χ.weight + 1 - (η.parity.val : ℤ)) = 1 := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_one, zpow_natCast, mul_neg_one, ← h, div_self (by simp)]
  by_contra hn
  rw [neg_one_zpow_eq_ite, ite_eq_right hn] at hp
  norm_num at hp

include B in
theorem norm (z : ComplexWeil) : (η.character (complexNorm z) : ℂ) =
    (χ.character z : ℂ) * (χ.character (star z) : ℂ) := by
  have h := B.equivariant (RealWeil.ofComplex z) (1, 0) (0, 1)
  rw [χ.realInducedRepresentation_ofComplex, χ.realInducedRepresentation_ofComplex,
    η.representation_apply, ← η.character_eq, RealWeil.abelianCoordinate_ofComplex] at h
  apply mul_right_cancel₀ B.nonzero
  rw [← h]
  have he (c : ℂ) : ((0, c) : ℂ × ℂ) = c • ((0, 1) : ℂ × ℂ) := by simp
  have hf (c : ℂ) : ((c, 0) : ℂ × ℂ) = c • ((1, 0) : ℂ × ℂ) := by simp
  simp only [mul_one, mul_zero, he (χ.character (star z) : ℂ), hf (χ.character z : ℂ),
    map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rw [mul_left_comm]

private theorem radial (t : ℝ) (s : ℂ) : (Real.exp t : ℂ) ^ s = Complex.exp (t * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]

include B in
theorem exponent_eq : η.exponent = 2 * χ.exponent := by
  have he : (fun t : ℝ => Complex.exp ((t : ℂ) * (2 * η.exponent))) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * (4 * χ.exponent))) := by
    funext t
    let z : ComplexWeil := Units.mk0 (Real.exp t : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
    have hz : star z = z := by
      apply Units.ext
      exact Complex.conj_ofReal (Real.exp t)
    have hn : (complexNorm z : ℝ) = Real.exp (t + t) := by
      change Complex.normSq (Real.exp t : ℂ) = _
      rw [Complex.normSq_ofReal, Real.exp_add]
    have hr : ‖(z : ℂ)‖ = Real.exp t := by simp [z]
    have h := B.norm z
    rw [hz, η.character_eq, χ.character_eq, hn, hr, abs_of_pos (Real.exp_pos _),
      div_self (Real.exp_pos _).ne', Complex.ofReal_one, one_pow, one_mul,
      show (z : ℂ) = (Real.exp t : ℂ) from rfl,
      div_self (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), one_zpow, one_mul,
      radial, radial, ← Complex.exp_add, Complex.ofReal_add] at h
    convert h using 2 <;> ring
  have hd (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp)
  have h := hd (2 * η.exponent)
  rw [he] at h
  linear_combination (norm := ring) (h.unique (hd (4 * χ.exponent))) / 2

private theorem plane_eq (h : χ.exponent = 0) :
    χ = characterOfParams χ.weight 0 := by
  have hc : χ.character = (characterOfParams χ.weight 0).character := by
    apply ContinuousMonoidHom.ext
    intro z
    apply Units.ext
    rw [χ.character_eq, ComplexCharacterData.character_eq, h]
    rfl
  suffices ∀ x y : ComplexCharacterData, x.character = y.character → x.weight = y.weight →
      x.exponent = y.exponent → x = y from this _ _ hc rfl h
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl
  rfl

private theorem center_eq (h : η.exponent = 0) :
    η = RealJacquetFrobenius.charData η.parity 0 := by
  have hc : η.character = (RealJacquetFrobenius.charData η.parity 0).character := by
    apply ContinuousMonoidHom.ext
    intro z
    apply Units.ext
    rw [η.character_eq, RealCharacterData.character_eq, h]
    rfl
  suffices ∀ x y : RealCharacterData, x.character = y.character → x.parity = y.parity →
      x.exponent = y.exponent → x = y from this _ _ hc rfl h
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl
  rfl

include B in
/-- The actual blocks, in plane-then-center order, at the standard real character
and unit root scale. The radial condition on the center follows from the bracket. -/
theorem spectrum_eq (n : ℕ+) (hχ : χ.exponent = 0) {X Y : RealBlocks}
    (hx : X.blocks = [.induced χ]) (hy : Y.blocks = [.character η]) :
    WallSpectrum.real 1 1 one_pos [(n, X), (2 * n, Y)] = spectrum n χ.weight η.parity := by
  have hη := B.exponent_eq.trans (by rw [hχ, mul_zero])
  rw [plane_eq hχ] at hx
  rw [center_eq hη] at hy
  cases X
  cases Y
  cases hx
  cases hy
  rfl

end WeilBracket
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
