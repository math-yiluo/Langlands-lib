import Langlands.Endoscopy.CoTempered.ArthurAdjoint

/-! # The adjoint scalar from the Frobenius and conductor comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart ClassicalReflection MainDiagram
open scoped ComplexConjugate

universe u g

private theorem conj_det {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {f : Module.End ℂ V} {g : Module.End ℂ W} (h : ConjugateMatrices f g) (z : ℂ) :
    conj (LinearMap.det (1 - z • f)) = LinearMap.det (1 - conj z • g) := by
  obtain ⟨n, v, w, he⟩ := h
  rw [← LinearMap.det_toMatrix v, ← LinearMap.det_toMatrix w,
    map_sub, map_sub, map_smul, map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_one, he,
    RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite conj]

private theorem conj_spectral {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {f : Module.End ℂ V} {g : Module.End ℂ W} (h : ConjugateMatrices f g)
    (q : ℝ) (hq : 1 < q) (z : ℂ) :
    conj (spectralL f q hq z) = spectralL g q hq (conj z) := by
  change conj (((Langlands.LocalFactor.eulerPolynomial f).eval
      (Complex.exp (-z * (Real.log q : ℂ))))⁻¹) =
    ((Langlands.LocalFactor.eulerPolynomial g).eval
      (Complex.exp (-(conj z) * (Real.log q : ℂ))))⁻¹
  rw [map_inv₀, eulerPolynomial_eval, eulerPolynomial_eval, conj_det h, ← Complex.exp_conj,
    map_mul, map_neg, Complex.conj_ofReal]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} {μ : SelfDualMeasure F (baseExtension F) ψ}
  {a b : BaseGrade F}

private theorem gradeL_conj (h : OppositeGrade μ a b) (z : ℂ) :
    conj (gradeL a z) = gradeL b (conj z) :=
  conj_spectral h.frobenius _ (card_gt_one F (baseExtension F)) z

private theorem epsilon_ne (z : ℂ) : gradeEpsilon μ a z ≠ 0 :=
  Units.ne_zero _

private theorem delta_exp {c : ℝ} (h : HasSlope μ a c) (z : ℂ) :
    gradeEpsilon μ a z / gradeEpsilon μ a (1 / 2 + z) =
      Complex.exp (c * (z - 1 / 2)) / Complex.exp (c * z) := by
  have h₀ := h (z - 1 / 2)
  rw [add_sub_cancel] at h₀
  rw [h z, h₀, mul_div_mul_left _ _ (epsilon_ne _)]

private theorem grade_conj (h : OppositeGrade μ a b) (z : ℂ) :
    conj (gradeFactor μ a z) = gradeFactor μ b (conj z) := by
  obtain ⟨c, ha, hb⟩ := h.slope
  unfold gradeFactor
  rw [delta_exp ha, delta_exp hb, map_div₀, map_div₀, gradeL_conj h, gradeL_conj h]
  simp only [map_div₀, ← Complex.exp_conj, map_mul, map_sub, map_add, map_one, map_ofNat,
    Complex.conj_ofReal]

private theorem block_conj {B C : ArthurBlock F} (h : B.Opposite μ C) (s : ℂ) :
    conj (B.factor μ s) = C.factor μ (conj s) := by
  unfold ArthurBlock.factor
  rw [map_mul, grade_conj h.1, grade_conj h.2, map_mul, map_ofNat]

private def gammaAt (μ : SelfDualMeasure F (baseExtension F) ψ) (a : BaseGrade F) (z : ℂ) : ℂ :=
  gradeEpsilon μ a z * gradeL a (1 + z) / gradeL a z

private theorem grade_inv (μ : SelfDualMeasure F (baseExtension F) ψ) (a : BaseGrade F) (z : ℂ) :
    (gradeFactor μ a z)⁻¹ = gammaAt μ a z / gradeEpsilon μ a (1 / 2 + z) := by
  unfold gradeFactor gammaAt
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

private theorem two_grades (μ : SelfDualMeasure F (baseExtension F) ψ) (B : ArthurBlock F) (s : ℂ) :
    twoGrades μ B.X B.Y B.T s = gammaAt μ B.mixed s * gammaAt μ B.pureGrade (2 * s) := by
  change gammaAt μ B.mixed ((↑(1 : ℕ) : ℂ) * s) * gammaAt μ B.pureGrade (2 * s) = _
  rw [Nat.cast_one, one_mul]

private theorem half_value (μ : SelfDualMeasure F (baseExtension F) ψ) (B : ArthurBlock F) (s : ℂ) :
    (halfValue μ B.X B.Y B.T s : ℂ) =
      gradeEpsilon μ B.mixed (1 / 2 + s) * gradeEpsilon μ B.pureGrade (1 / 2 + 2 * s) := rfl

private theorem block_inv (μ : SelfDualMeasure F (baseExtension F) ψ) (B : ArthurBlock F) (s : ℂ) :
    (B.factor μ s)⁻¹ = arthurSameLevi μ B.X B.Y B.T s := by
  unfold arthurSameLevi ArthurBlock.factor
  rw [mul_inv, grade_inv, grade_inv, two_grades μ B, half_value μ B, div_mul_div_comm]

private theorem block_mul (μ : SelfDualMeasure F (baseExtension F) ψ) (B : ArthurBlock F)
    (I : InversionFields ψ) (s : ℂ) :
    B.multiplier μ I s = B.left μ I s * (B.factor μ s)⁻¹ := by
  rw [block_inv]
  unfold ArthurBlock.multiplier ArthurBlock.left gradedMultiplier arthurLeft arthurSameLevi
  rw [mul_inv, inv_inv, mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _)]

private theorem left_shift (μ : SelfDualMeasure F (baseExtension F) ψ) (B : ArthurBlock F)
    (I : InversionFields ψ) {c d : ℝ} (hc : HasSlope μ B.mixed c)
    (hd : HasSlope μ B.pureGrade d) (s : ℂ) :
    B.left μ I s = B.left μ I 0 * (Complex.exp (c * s) * Complex.exp (d * (2 * s))) := by
  unfold ArthurBlock.left arthurLeft
  rw [half_value μ B s, half_value μ B 0, hc s, hd (2 * s), mul_zero, add_zero]
  ac_rfl

private theorem left_conj {B C : ArthurBlock F} (I I' : InversionFields ψ) (ζ : ℂˣ)
    (h : B.Opposite μ C) (hn : ‖B.left μ I 0‖ = 1)
    (hk : (ζ : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1) (s : ℂ) :
    conj (B.left μ I s) = (ζ : ℂ) * C.left μ I' (conj s) := by
  have hc : B.left μ I 0 * conj (B.left μ I 0) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hn, one_pow, Complex.ofReal_one]
  have h₀ := left_inv_eq_right_inv hk hc
  obtain ⟨c, hc₁, hc₂⟩ := h.1.slope
  obtain ⟨d, hd₁, hd₂⟩ := h.2.slope
  rw [left_shift μ B I hc₁ hd₁ s, left_shift μ C I' hc₂ hd₂ (conj s), map_mul, ← h₀]
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat, mul_assoc]

set_option maxHeartbeats 800000 in
theorem arthurAdjoint : ArthurAdjointStatement.{u,g} := by
  intro G _ _ _ _ D w r r' e A
  constructor
  · intro p _ F ψ μ B C I h s
    refine ⟨?_, block_inv μ B s, block_mul μ B I s⟩
    rw [ArthurBlock.oppositeFactor, neg_neg, block_conj h]
  · rintro ⟨p, hp, F, ψ, μ, blocks, fields, ζ, h, hn, hk, hf, hr⟩ s hs
    let B := blocks D.toLevi w.pullback
    let C := blocks w.pullback D.toLevi
    let I := fields w.rep
    let I' := fields w.rep⁻¹
    rw [hf s hs, hr (-conj s) ⟨s, hs, rfl⟩, neg_neg, block_mul μ B I, block_mul μ C I',
      map_mul, map_inv₀, block_conj h, left_conj I I' ζ h hn hk, mul_assoc]

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
