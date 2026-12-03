import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.DeterminantSupportReduction
import Langlands.BaseChange.SatakeCharacter
import Langlands.BaseChange.SphericalDeterminantSlices
import Langlands.BaseChange.UnramifiedInductionHecke
import Langlands.ClassFieldTheory.Local.NormOrderProof

/-! # Determinant homogeneous tests for unramified induction -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified Langlands.JacquetLanglands
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem expand_eulerPolynomial_scale {n m : ℕ} {s : Eigenvalues n} {t : Eigenvalues m}
    {d : ℕ} (hd : 0 < d) (h : s.eulerPolynomial = Polynomial.expand ℂ d t.eulerPolynomial)
    (z : ℂˣ) :
    (Eigenvalues.scale z s).eulerPolynomial =
      Polynomial.expand ℂ d (Eigenvalues.scale (z ^ d) t).eulerPolynomial := by
  ext i
  rw [Eigenvalues.eulerPolynomial_scale_coeff, h, Polynomial.coeff_expand hd,
    Polynomial.coeff_expand hd]
  by_cases hi : d ∣ i
  · rw [ite_eq_left hi, ite_eq_left hi, Eigenvalues.eulerPolynomial_scale_coeff,
      Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_div_cancel' hi]
  · simp [hi]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  {d rG rH : ℕ} {b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH}

/-- The induction homomorphism sends a determinant twist with parameter `z`
to the determinant twist with parameter `z ^ d`. -/
theorem IsUnramifiedInductionHeckeHom.determinantTwist_eq
    (hb : IsUnramifiedInductionHeckeHom F E d rG rH b)
    (hn : rG + 1 = (rH + 1) * d) (φ : SphericalHeckeAlgebra F rG) (z : ℂˣ) :
    b (determinantTwist F rG z φ) = determinantTwist E rH (z ^ d) (b φ) := by
  have hd : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hn
    exact Nat.succ_ne_zero _ hn
  apply sub_eq_zero.mp
  apply (satakeCharacter.{v} p E rH).2
  intro t ωE hE
  obtain ⟨s, hst⟩ := exists_expandedEulerPolynomial hd hn t
  obtain ⟨ωF, hF⟩ := (satakeCharacter.{u} p F rG).1 s
  have h₁ := DFunLike.congr_fun (hb s t ωF ωE hst hF hE) (determinantTwist F rG z φ)
  have h₂ := DFunLike.congr_fun
    (hb (Eigenvalues.scale z s) (Eigenvalues.scale (z ^ d) t)
      (ωF.comp (determinantTwist F rG z)) (ωE.comp (determinantTwist E rH (z ^ d)))
      (expand_eulerPolynomial_scale hd hst z)
      (hF.comp_determinantTwist F rG z) (hE.comp_determinantTwist E rH (z ^ d))) φ
  rw [map_sub, sub_eq_zero]
  exact h₁.trans h₂.symm

/-- An induced spherical test coming from a single determinant order vanishes off the
corresponding order divided by the extension degree. -/
theorem IsUnramifiedInductionHeckeHom.eq_zero_off_determinantOrder
    (hb : IsUnramifiedInductionHeckeHom F E d rG rH b)
    (hn : rG + 1 = (rH + 1) * d) (a : ℤ) (φ : SphericalHeckeAlgebra F rG)
    (hφ : ∀ g, matrixDeterminantOrder F rG g ≠ a → φ g = 0)
    (h : GeneralLinear (rH + 1) E.Carrier)
    (hh : (d : ℤ) * matrixDeterminantOrder E rH h ≠ a) : b φ h = 0 := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have hTwist : determinantTwist F rG z φ = ((z ^ a : ℂˣ) : ℂ) • φ := by
    apply Hecke.HeckeAlgebra.Corner.ext'
    intro g
    rw [determinantTwist_apply]
    change ((z ^ matrixDeterminantOrder F rG g : ℂˣ) : ℂ) * φ g =
      ((z ^ a : ℂˣ) : ℂ) * φ g
    by_cases hg : matrixDeterminantOrder F rG g = a
    · rw [hg]
    · rw [hφ g hg, mul_zero, mul_zero]
  have hEval := congrArg (fun f : SphericalHeckeAlgebra E rH => f h)
    (hb.determinantTwist_eq hn φ z)
  rw [hTwist, map_smul] at hEval
  change ((z ^ a : ℂˣ) : ℂ) * b φ h = determinantTwist E rH (z ^ d) (b φ) h at hEval
  rw [determinantTwist_apply] at hEval
  by_contra hne
  have hSame := mul_right_cancel₀ hne hEval
  have hz (k : ℤ) : ((z ^ k : ℂˣ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [Units.val_zpow_eq_zpow_val, Complex.ofReal_zpow]
    rfl
  change ((z ^ a : ℂˣ) : ℂ) = (((z ^ d) ^ matrixDeterminantOrder E rH h : ℂˣ) : ℂ) at hSame
  rw [← zpow_natCast z d, ← zpow_mul, hz, hz] at hSame
  exact hh (((zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp
    (Complex.ofReal_injective hSame)).symm)

variable (F E) [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

/-- For determinant order outside `dℤ`, both integrals in the cyclic transfer relation vanish. -/
theorem areKappaMatching_of_not_dvd_determinantOrder (hn : rG + 1 = (rH + 1) * d)
    (bas : Module.Basis (Fin d) F.Carrier E.Carrier)
    (he : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (κ : F.Carrierˣ →* Circle) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (hb : IsUnramifiedInductionHeckeHom F E d rG rH b)
    (a : ℤ) (ha : ¬ (d : ℤ) ∣ a) (φ : SphericalHeckeAlgebra F rG)
    (hφ : ∀ g, matrixDeterminantOrder F rG g ≠ a → φ g = 0) :
    AreKappaMatching bas κ σ e
      (Measure.map
        (Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv)
        (sphericalHaar F rG)) (sphericalHaar E rH)
      (⇑φ ∘ (Units.mapEquiv
        (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv).symm) ⇑(b φ) := by
  classical
  intro γ _ _ _ _ _ _ _ νH νG _ _ _
  let ρ := Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv
  let g := restrictionEmbedding bas (rH + 1) γ
  have hdet (x : GeneralLinear ((rH + 1) * d) F.Carrier) :
      GeneralLinear.determinant (ρ.symm x) = GeneralLinear.determinant x := by
    apply Units.ext
    change (x.val.submatrix (finCongr hn) (finCongr hn)).det = x.val.det
    exact Matrix.det_submatrix_equiv_self (finCongr hn) x.val
  have hDegree : Module.finrank F.Carrier E.Carrier = d := by
    rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
  have hZeroG (x : GeneralLinear ((rH + 1) * d) F.Carrier) :
      φ (ρ.symm (x⁻¹ * g * x)) = 0 := by
    apply hφ
    intro hx
    apply ha
    use matrixDeterminantOrder E rH γ
    rw [← hx, matrixDeterminantOrder, hdet, map_mul, map_mul, map_inv, mul_right_comm,
      inv_mul_cancel, one_mul, show GeneralLinear.determinant g =
        LocalClassField.normUnits F.Carrier E.Carrier (GeneralLinear.determinant γ) from
        determinant_restrictionEmbedding bas γ,
      LocalClassField.ord_normUnits_of_unramified F E _ _ he, hDegree]
    rfl
  have hZeroH (x : GeneralLinear (rH + 1) E.Carrier) : b φ x = 0 := by
    apply hb.eq_zero_off_determinantOrder hn a φ hφ
    exact fun h => ha ⟨matrixDeterminantOrder E rH x, h.symm⟩
  have hOrbG : kappaOrbitalIntegral κ g νG (⇑φ ∘ ρ.symm) = 0 := by
    unfold kappaOrbitalIntegral
    split_ifs with hω
    · have hF : weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hω (⇑φ ∘ ρ.symm) =
          fun _ => 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => rw [weightedOrbitFunction_mk, Function.comp_apply, hZeroG, mul_zero]
      rw [weightedOrbitalIntegral, hF, integral_zero]
    · rfl
  have hF : twistedOrbitFunction (MonoidHom.id _) γ ⇑(b φ) = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact hZeroH _
  change inductionTransferFactor bas κ σ e γ * kappaOrbitalIntegral κ g νG (⇑φ ∘ ρ.symm) = _
  rw [hOrbG, mul_zero, orbitalIntegral, twistedOrbitalIntegral, hF, integral_zero]

/-- The determinant support of the spherical induction map. -/
def CyclicInductionDeterminantSupportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p) (d rG rH : ℕ),
    rG + 1 = (rH + 1) * d →
    ∀ b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH,
      IsUnramifiedInductionHeckeHom F E d rG rH b →
      ∀ (a : ℤ) (φ : SphericalHeckeAlgebra F rG),
        (∀ g, matrixDeterminantOrder F rG g ≠ a → φ g = 0) →
        ∀ h : GeneralLinear (rH + 1) E.Carrier,
          (d : ℤ) * matrixDeterminantOrder E rH h ≠ a → b φ h = 0

theorem cyclicInductionDeterminantSupport : CyclicInductionDeterminantSupportStatement.{u, v} := by
  intro p _ F E d rG rH hn b hb
  exact hb.eq_zero_off_determinantOrder hn

end Langlands.BaseChange
