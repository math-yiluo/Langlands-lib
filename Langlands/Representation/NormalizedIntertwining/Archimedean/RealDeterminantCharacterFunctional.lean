import Langlands.Representation.Archimedean.RealPrincipalSeriesDualityProof
import Langlands.Representation.Archimedean.RealStrictCharacterLanglandsQuotient
import Langlands.Representation.Archimedean.RealLeviTwoBlock

/-! # The real principal-series functional of a determinant character -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The pullback of a real character along the determinant. -/
def realDetCharacter (p : RealCharacterData) (g : Langlands.GeneralLinear n ℝ) : ℂ :=
  (p.character (determinant g) : ℂ)

@[simp] theorem realDetCharacter_one (p : RealCharacterData) :
    realDetCharacter (n := n) p 1 = 1 := by
  simp [realDetCharacter]

private theorem realDetCharacter_mul (p : RealCharacterData) (g h : Langlands.GeneralLinear n ℝ) :
    realDetCharacter p (g * h) = realDetCharacter p g * realDetCharacter p h := by
  simp only [realDetCharacter, map_mul, Units.val_mul]

private theorem realDetCharacter_inv (p : RealCharacterData) (g : Langlands.GeneralLinear n ℝ) :
    realDetCharacter p.inverse g * realDetCharacter p g = 1 := by
  simp only [realDetCharacter, RealCharacterData.inverse_character]
  change (((p.character (determinant g))⁻¹ : ℂˣ) : ℂ) * _ = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The determinant pullback is smooth on the invertible real matrices. -/
theorem contMDiff_realDetCharacter (p : RealCharacterData) :
    ContMDiff (matrixModel ℝ n) 𝓘(ℝ, ℂ) ∞ (realDetCharacter (n := n) p) := by
  refine contMDiff_of_contDiffOn
    (ψ := fun y : Matrix (Fin n) (Fin n) ℝ =>
      (((y.det / |y.det| : ℝ) : ℂ) ^ p.parity.val) *
        ((|y.det| : ℝ) : ℂ) ^ p.exponent) ?_ (fun g => p.character_eq _)
  intro y hy
  have hdet : y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det y).mp hy).ne_zero
  have hd : ContDiff ℝ ∞ (fun y : Matrix (Fin n) (Fin n) ℝ => y.det) :=
    PrincipalSeriesExtension.contDiff_det_comp fun i j =>
      PrincipalSeriesExtension.contDiff_entry i j
  have ha := (contDiffAt_abs hdet).comp y hd.contDiffAt
  have hs := (Complex.ofRealCLM.contDiff.contDiffAt.comp y
    (hd.contDiffAt.div ha (abs_ne_zero.mpr hdet))).pow p.parity.val
  exact (hs.mul (PrincipalSeriesExtension.contDiffAt_ofReal_cpow ha
    (abs_pos.mpr hdet) p.exponent)).contDiffWithinAt

private theorem realDetCharacter_rightTranslation (p : RealCharacterData)
    (g : Langlands.GeneralLinear n ℝ) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℝ) g (realDetCharacter p) =
      realDetCharacter p g • realDetCharacter p := by
  funext h
  change realDetCharacter p (h * g) = realDetCharacter p g * realDetCharacter p h
  rw [realDetCharacter_mul, mul_comm]

private theorem realDetCharacter_rightDerivative (p : RealCharacterData)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p) =
      rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p) 1 • realDetCharacter p := by
  funext g
  have h := rightDerivative_mul_left_of_eq (F := ℝ) (N := n) (contMDiff_realDetCharacter p)
    (a := g) (c := realDetCharacter p g) (fun h => realDetCharacter_mul p g h) X 1
  rw [mul_one] at h
  rw [h, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem realDetCharacter_inv_rightDerivative (p : RealCharacterData)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p.inverse) 1 =
      -rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p) 1 := by
  have h := RealPrincipalSeriesDuality.rightDerivative_mul_fun
    (contMDiff_realDetCharacter p.inverse) (contMDiff_realDetCharacter p) X 1
  have hconst : (fun g : Langlands.GeneralLinear n ℝ =>
      realDetCharacter p.inverse g * realDetCharacter p g) = fun _ => (1 : ℂ) :=
    funext (realDetCharacter_inv p)
  have hzero : rightDerivative (matrixModel ℝ n) X (fun _ : Langlands.GeneralLinear n ℝ => (1 : ℂ))
      1 = 0 := by simp only [rightDerivative, mfderiv_const]; rfl
  rw [hconst, hzero, realDetCharacter_one, realDetCharacter_one, mul_one, one_mul] at h
  linear_combination -h

private abbrev Standard (n : ℕ) (cs : List RealCharacterData) :=
  kFiniteFunctions (realStandardModule n (cs.map RealBlock.character)) (unitaryCompact ℝ n)

private abbrev modulusTerm (n i : ℕ) (x : ℝˣ) : ℂ :=
  ((‖(x : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ (((n : ℂ) - 1) / 2 - (i : ℂ))

private theorem realDetCharacter_inv_mem (cs : List RealCharacterData) (p : RealCharacterData)
    (hcs : ∀ i < n, ∀ x : ℝˣ, realPositionCharacter (cs.map RealBlock.character) i x =
      (p.character x : ℂ) * modulusTerm n i x) :
    realDetCharacter (n := n) p.inverse ∈
      kFiniteFunctions (realStandardModule n ((cs.map RealCharacterData.inverse).map RealBlock.character))
        (unitaryCompact ℝ n) := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [RealStrictCharacterLanglandsQuotient.realStandardModule_eq (fun d hd => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
      exact ⟨c, rfl⟩), mem_principalSeries_iff]
    refine ⟨contMDiff_realDetCharacter p.inverse, fun a u g => ?_⟩
    have hd : determinant ((Iwasawa.diagonalUnits a : Langlands.GeneralLinear n ℝ) * u.val * g) =
        (∏ i, a i) * determinant g := by
      apply Units.ext
      simpa only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Units.coe_prod] using
        RealLeviTwoBlock.det_diagonalUnits_mul a u g
    simp only [realDetCharacter, hd, map_mul, map_prod, Units.val_mul, Units.coe_prod,
      principalSeriesCharacter]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hinv := realPositionCharacter_map_inverse_mul cs i (a i)
    rw [hcs i i.2 (a i)] at hinv
    rw [RealCharacterData.inverse_character]
    change ((p.character (a i))⁻¹ : ℂˣ).val = _
    rw [Units.val_inv_eq_inv_val]
    exact (eq_inv_of_mul_eq_one_left (by linear_combination hinv)).symm
  · rw [mem_kFiniteVectors_iff]
    have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact ℝ n =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℝ) k.val
          (realDetCharacter (n := n) p.inverse)) ≤ ℂ ∙ realDetCharacter (n := n) p.inverse := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe]
      beta_reduce
      rw [realDetCharacter_rightTranslation]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact Submodule.finiteDimensional_of_le hle

/-- A real principal series with character positions equal to a common character times the
Borel half-modulus has a nonzero functional transforming by the common determinant character. -/
def RealDeterminantCharacterFunctionalStatement : Prop :=
  ∀ (n : ℕ) (cs : List RealCharacterData) (p : RealCharacterData),
    (∀ i < n, ∀ x : ℝˣ, realPositionCharacter (cs.map RealBlock.character) i x =
      (p.character x : ℂ) * modulusTerm n i x) →
    ∃ L : Standard n cs →ₗ[ℂ] ℂ,
      L ≠ 0 ∧
      (∀ k f, L (realStandardRep n (cs.map RealBlock.character) k f) =
        realDetCharacter p (Unitary.toUnits k) * L f) ∧
      (∀ X f, L (realStandardLie n (cs.map RealBlock.character) (1 ⊗ₜ X) f) =
        rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p) 1 * L f)

theorem realDeterminantCharacterFunctional : RealDeterminantCharacterFunctionalStatement := by
  intro n cs p hcs
  let ds := cs.map RealBlock.character
  let cs' := cs.map RealCharacterData.inverse
  let ds' := cs'.map RealBlock.character
  have hmem := realDetCharacter_inv_mem cs p (n := n) hcs
  let φ : Standard n cs' := ⟨realDetCharacter p.inverse, hmem⟩
  have hφ : φ ≠ 0 := by
    intro h
    have he := congrFun (congrArg Subtype.val h) 1
    change realDetCharacter p.inverse (1 : Langlands.GeneralLinear n ℝ) = 0 at he
    simp at he
  obtain ⟨Q, hQK, hQL, hQnd⟩ := RealPrincipalSeriesDuality.realPrincipalSeriesDuality n cs cs'
    (fun i x => by rw [mul_comm]; exact realPositionCharacter_map_inverse_mul cs i x)
  let L : Standard n cs →ₗ[ℂ] ℂ := Q.flip φ
  obtain ⟨f₀, hf₀⟩ := hQnd φ hφ
  refine ⟨L, fun h => hf₀ (LinearMap.congr_fun h f₀), ?_, ?_⟩
  · intro k f
    have hk : realStandardRep n ds' k φ = realDetCharacter p.inverse (Unitary.toUnits k) • φ :=
      Subtype.ext (realDetCharacter_rightTranslation p.inverse (Unitary.toUnits k))
    have h := hQK ⟨Unitary.toUnits k, k.2⟩ f φ (realStandardRep n ds k f).2
      (realStandardRep n ds' k φ).2
    change Q (realStandardRep n ds k f) (realStandardRep n ds' k φ) = Q f φ at h
    rw [hk, map_smul, smul_eq_mul] at h
    change Q (realStandardRep n ds k f) φ = realDetCharacter p (Unitary.toUnits k) * Q f φ
    rw [← h, ← mul_assoc, mul_comm (realDetCharacter p _), realDetCharacter_inv, one_mul]
  · intro X f
    have hfa : rightDerivative (matrixModel ℝ n) X f.val ∈ Standard n cs :=
      realStandardLie_one_tmul_apply_coe n ds X f ▸ (realStandardLie n ds (1 ⊗ₜ X) f).2
    have hφa : rightDerivative (matrixModel ℝ n) X φ.val ∈ Standard n cs' :=
      realStandardLie_one_tmul_apply_coe n ds' X φ ▸ (realStandardLie n ds' (1 ⊗ₜ X) φ).2
    have h := hQL X f φ hfa hφa
    have hf' : (⟨_, hfa⟩ : Standard n cs) = realStandardLie n ds (1 ⊗ₜ X) f :=
      Subtype.ext (realStandardLie_one_tmul_apply_coe n ds X f).symm
    have hφ' : (⟨_, hφa⟩ : Standard n cs') =
        rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p.inverse) 1 • φ :=
      Subtype.ext (realDetCharacter_rightDerivative p.inverse X)
    rw [hf', hφ', map_smul, smul_eq_mul, realDetCharacter_inv_rightDerivative] at h
    change Q (realStandardLie n ds (1 ⊗ₜ X) f) φ =
      rightDerivative (matrixModel ℝ n) X (realDetCharacter (n := n) p) 1 * Q f φ
    linear_combination h

end Langlands.NormalizedIntertwining.Archimedean
