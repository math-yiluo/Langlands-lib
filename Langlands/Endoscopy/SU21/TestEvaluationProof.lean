import Langlands.Endoscopy.SU21.TestEvaluation
import Langlands.Endoscopy.SU21.CentralAverageProof
import Langlands.Endoscopy.SU21.TraceIdentityProof
import Langlands.Endoscopy.SU21.TestSectionProof
import Langlands.Endoscopy.TateRecoveryProof
import Langlands.Endoscopy.TateRecoveryTranslation
import Langlands.Endoscopy.TateRecoveryPadicZeta
import Langlands.Endoscopy.TateStripProof

/-!
# The three-gamma evaluation of an intertwined tensor section

This module proves `Langlands.Endoscopy.SU21.TestEvaluationStatement`, the evaluation of the
Whittaker integral of the intertwined test section in the proof of Proposition 2.7.4 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §2.7, printed pp. 61–62, before the relation between
the λ-factor and the gamma factors is used.

On the strip `0 < Re s < 1/2` every integral converges absolutely. The central average
(`centralAverage`) writes the inner integral at `b` as a constant times the Tate integral
`Z(2s, ρ, φ_b)` of the translate `φ_b`, where `ρ(x) = χ(x x̄)`. Tate's functional equation on
the unitary strip (`TateRecovery.tateStrip`) turns it into `TateRecovery.translatedZeta`
divided by `γ_E(2s, ρ)`, and Lemma 2.7.1 at `-1` (`TateRecovery.recovery`) integrates the
result against `ψ_E(-b)`. Lemma 2.7.2 (`traceIdentity`) evaluates the line integral, and the
factors involving `2` cancel because the base change of `μ` is trivial on `Fˣ`.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root

namespace Langlands.Endoscopy.SU21

universe u v

namespace TestEvaluationProof

section Characters

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- The ratio `a / ā` is trivial on the image of `Fˣ`. -/
theorem ratio_algebraMap (a : Fˣ) :
    ratio F (Units.map (algebraMap F E).toMonoidHom a) = 1 := by
  apply Subtype.ext
  change Units.map (algebraMap F E).toMonoidHom a /
    barUnit (fieldInvolution F E) (Units.map (algebraMap F E).toMonoidHom a) = 1
  rw [div_eq_one]
  ext
  simp [barUnit_val]

theorem neg_one_mul_bar : (-1 : Eˣ) * barUnit (fieldInvolution F E) (-1) = 1 := by
  ext
  simp [barUnit_val]

variable [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]

theorem inducingChar_apply (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (a : Eˣ) : inducingChar χ μ a = χ a * (μ (ratio F a))⁻¹ := rfl

theorem inducingChar_unitary (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) (a : Eˣ) :
    ‖(inducingChar χ μ a : ℂ)‖ = 1 := by
  rw [inducingChar_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hχ, hμ,
    inv_one, mul_one]

theorem normLift_apply (χ : Quasicharacter E) (a : Eˣ) :
    normLift F χ a = χ (a * barUnit (fieldInvolution F E) a) := rfl

theorem normLift_unitary (χ : Quasicharacter E) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (a : Eˣ) :
    ‖(normLift F χ a : ℂ)‖ = 1 := by
  rw [normLift_apply]
  exact hχ _

/-- `ρ(-1) = χ((-1)(-1)) = 1`. -/
theorem normLift_neg_one (χ : Quasicharacter E) : (normLift F χ (-1) : ℂ) = 1 := by
  rw [normLift_apply, neg_one_mul_bar, map_one, Units.val_one]

/-- The ratio character is trivial on `Fˣ`, so `κ = χ μ̃⁻¹` and `χ` restrict to the same
character of `Fˣ`. -/
theorem restrictChar_inducingChar [IsTopologicalRing F] (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ) :
    restrictChar F (inducingChar χ μ) = restrictChar F χ := by
  ext a
  change ((inducingChar χ μ (Units.map (algebraMap F E).toMonoidHom a) : ℂˣ) : ℂ) =
    ((χ (Units.map (algebraMap F E).toMonoidHom a) : ℂˣ) : ℂ)
  rw [inducingChar_apply, ratio_algebraMap, map_one, inv_one, mul_one]

theorem inducingChar_two [CharZero E] (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ) :
    inducingChar χ μ (Units.mk0 (2 : E) two_ne_zero) = χ (Units.mk0 (2 : E) two_ne_zero) := by
  have h : Units.mk0 (2 : E) two_ne_zero = Units.map (algebraMap F E).toMonoidHom
      (Units.mk0 (2 : F) (by
        intro h2
        have := congrArg (algebraMap F E) h2
        rw [map_ofNat, map_zero] at this
        exact two_ne_zero this)) := by
    ext
    simp only [Units.val_mk0, Units.coe_map]
    exact (map_ofNat (algebraMap F E) 2).symm
  rw [inducingChar_apply, h, ratio_algebraMap, map_one, inv_one, mul_one]

end Characters

section Absolute

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

theorem absPower_neg_one (t : ℂ) : TateRecovery.absPower (-1 : Eˣ) t = 1 := by
  simp [TateRecovery.absPower]

theorem absPower_two_cancel (a : Eˣ) (s : ℂ) :
    TateRecovery.absPower a (1 / 2 - s) * TateRecovery.absPower a (s - 1 / 2) = 1 := by
  unfold TateRecovery.absPower
  rw [← Complex.exp_add, ← add_mul, show (1 / 2 - s + (s - 1 / 2) : ℂ) = 0 by ring, zero_mul,
    Complex.exp_zero]

end Absolute

section Line

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [TopologicalSpace F] [TopologicalSpace E] [MeasurableSpace E]

/-- At the origin the line Fourier transform is the total integral. -/
theorem lineFourier_zero (ψ : UnitaryAdditiveCharacter F)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (h : TraceZero F E → ℂ) :
    lineFourier ψ dy h 0 = ∫ c, h c ∂dy.measure := by
  unfold lineFourier
  congr 1
  funext t
  simp [beta]

end Line

/-- The scalar bookkeeping of the final step: the factors involving `2` cancel. -/
theorem final_algebra {c c' a₁ a₂ H L γF γκ γρ Φ : ℂ} (hc : c' * c = 1) (ha : a₁ * a₂ = 1)
    (hL : L = c * a₂ * (γF / γκ)) :
    c' * a₁ * H * L * γρ⁻¹ * (Φ * 1⁻¹ * 1) = γF / (γκ * γρ) * (Φ * H) := by
  subst hL
  calc _ = (c' * c) * (a₁ * a₂) * (γF / (γκ * γρ)) * (Φ * H) := by ring
    _ = _ := by rw [hc, ha]; ring

end TestEvaluationProof

open TestEvaluationProof

/-- The Whittaker integral of the intertwined test section on `0 < Re s < 1/2`:
convergence and the ratio of three Tate gamma factors. -/
theorem testEvaluation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    TestEvaluationStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace E.Carrier := ⟨rfl⟩
  let := borel E.Carrierˣ
  let : BorelSpace E.Carrierˣ := ⟨rfl⟩
  intro _ ψ dx dy dz hdx hdy hdz χ μ hχ hμ s hs₀ hs₁
  dsimp only
  intro φ h f hφ hf
  have hκ := inducingChar_unitary χ μ hχ hμ
  have hρ := normLift_unitary (F := F.Carrier) χ hχ
  have h2s : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  -- The central average on the smaller strip.
  have hCA := fun b => (centralAverage F.Carrier E.Carrier dz dy χ μ hχ hμ s hs₀ φ h f hf b).2 hs₁
  -- Tate's functional equation on `E` for `ρ` at `2s`.
  obtain ⟨-, -, hγρ, hfeρ⟩ := TateRecovery.tateStrip E TE (normLift F.Carrier χ)
    (TF.traceCharacter TE ψ) dz (2 * s) hρ hdz (by rw [h2s]; linarith) (by rw [h2s]; linarith)
  have hZ : ∀ b, TateRecovery.translatedZeta (TF.traceCharacter TE ψ) dz φ (normLift F.Carrier χ)
      (2 * s) b =
      TateRecovery.tateGamma TE (normLift F.Carrier χ) (TF.traceCharacter TE ψ) dz (2 * s) *
        ∫ x, TateRecovery.tateIntegrand (TateRecovery.translate φ b) (normLift F.Carrier χ)
          (2 * s) x ∂TateRecovery.multiplicativeMeasure dz := by
    intro b
    have hb := (TateRecovery.translation E.Carrier (TF.traceCharacter TE ψ) dz φ b).1
    have hfe := (hfeρ ⟨TateRecovery.translate φ b, hb⟩).2.2
    rw [TateRecovery.translatedZeta, (TateRecovery.padicZeta E TE dz _ _ _).2,
      (TateRecovery.padicZeta E TE dz _ _ _).2]
    exact hfe
  -- Recovery of the Fourier transform at `-1`.
  obtain ⟨-, hgint, hgval, haux⟩ := TateRecovery.recovery E.Carrier (TF.traceCharacter TE ψ) dz φ
    (normLift F.Carrier χ) (2 * s) (-1) hdz hρ hφ
  beta_reduce at hgval
  -- Lemma 2.7.2 for `κ = χ μ̃⁻¹`.
  obtain ⟨-, -, hγκ, -⟩ := TateRecovery.tateStrip E TE (inducingChar χ μ) (TF.traceCharacter TE ψ)
    dz s hκ hdz hs₀ (by linarith)
  obtain ⟨-, -, hLval, -⟩ := traceIdentity F E TF TE ψ dx dy dz hdx hdy hdz
    (inducingChar χ μ) hκ s hs₁
  have hL := hLval hγκ
  rw [restrictChar_inducingChar, inducingChar_two] at hL
  beta_reduce at hL
  -- The Whittaker integral of the test section itself.
  have hTS := ((testSection F.Carrier E.Carrier ψ dz dy hdz hdy).2 χ μ hχ hμ s φ h).2 f hf
  have hψ : ψ.tracePullback (E := E.Carrier) = TF.traceCharacter TE ψ := rfl
  rw [hψ, lineFourier_zero] at hTS
  -- Assembly.
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = (χ (Units.mk0 (2 : E.Carrier) two_ne_zero) : ℂ)⁻¹ *
      TateRecovery.absPower (Units.mk0 (2 : E.Carrier) two_ne_zero) (1 / 2 - s) *
      (∫ c, h c ∂dy.measure) * lineIntegral dy (inducingChar χ μ) s *
      (TateRecovery.tateGamma TE (normLift F.Carrier χ) (TF.traceCharacter TE ψ) dz (2 * s))⁻¹ :=
    ⟨_, rfl⟩
  have hinner : ∀ b, (∫ c, cell (intertwine dz dy f) 1 b c *
      (TF.traceCharacter TE ψ).complex (-b) ∂dy.measure) =
      C * (TateRecovery.translatedZeta (TF.traceCharacter TE ψ) dz φ (normLift F.Carrier χ)
        (2 * s) b * (TF.traceCharacter TE ψ).complex (((-1 : E.Carrierˣ) : E.Carrier) * b)) := by
    intro b
    rw [integral_mul_const, (hCA b).2.2, hZ b, hC, Units.val_neg, Units.val_one, neg_one_mul]
    field_simp
  have hW : whittaker (TF.traceCharacter TE ψ) dz dy (intertwine dz dy f) =
      ∫ b, C * (TateRecovery.translatedZeta (TF.traceCharacter TE ψ) dz φ (normLift F.Carrier χ)
        (2 * s) b * (TF.traceCharacter TE ψ).complex (((-1 : E.Carrierˣ) : E.Carrier) * b))
        ∂dz.measure :=
    integral_congr_ae (ae_of_all _ hinner)
  refine ⟨⟨fun b => (hCA b).2.1, (hgint.const_mul C).congr (ae_of_all _ fun b => (hinner b).symm)⟩,
    ?_⟩
  have hχ2 : (χ (Units.mk0 (2 : E.Carrier) two_ne_zero) : ℂ) ≠ 0 := Units.ne_zero _
  rw [hW, integral_const_mul, hgval, haux, normLift_neg_one, absPower_neg_one, Units.val_neg,
    Units.val_one, hTS, hC]
  exact final_algebra (inv_mul_cancel₀ hχ2) (absPower_two_cancel _ s) hL

end Langlands.Endoscopy.SU21
