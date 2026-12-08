import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus
import Langlands.Representation.Archimedean.RealPrincipalSeriesDualityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactExponentTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction

/-! # The real block Lie action in fixed compact coordinates -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

attribute [simp] changeExponents_self

/-- The changes of exponents are linear equivalences preserving the compact restriction. -/
def changeExponentsEquiv (π : Blocks F B) (s t : Fin B.length → ℂ) :
    inducedKFinite π s ≃ₗ[ℂ] inducedKFinite π t :=
  LinearEquiv.ofLinearMap (changeExponents B π s t) (changeExponents B π t s)
    (by ext f : 1; exact (changeExponents_changeExponents π t s t f).trans (changeExponents_self π t f))
    (by ext f : 1; exact (changeExponents_changeExponents π s t s f).trans (changeExponents_self π s f))

/-- Changing exponents commutes with the compact group action. -/
theorem changeExponents_comm_inducedRep (π : Blocks F B) (s t : Fin B.length → ℂ)
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    changeExponents B π s t (inducedRep π s q f) =
      inducedRep π t q (changeExponents B π s t f) := by
  let k : unitaryCompact F N := ⟨Unitary.toUnits q, q.property⟩
  apply Subtype.ext
  funext g
  change exponentWeight B (t - s) g * f.val (g * k.val) =
    exponentWeight B (t - s) (g * k.val) * f.val (g * k.val)
  rw [exponentWeight_mul_unitary]

private theorem exponentWeight_ne_zero (d : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F) :
    exponentWeight B d g ≠ 0 := Complex.exp_ne_zero _

private theorem exponentWeight_neg_mul (d : Fin B.length → ℂ) (g : Langlands.GeneralLinear N F) :
    exponentWeight B (-d) g * exponentWeight B d g = 1 := by
  rw [← exponentWeight_add, neg_add_cancel]
  simp [exponentWeight]

private abbrev realDirection (d : Fin B.length → ℝ) : Fin B.length → ℂ :=
  fun i => d i

private theorem exponentWeight_real_pos (d : Fin B.length → ℝ) (g : Langlands.GeneralLinear N F) :
    0 < (exponentWeight B (realDirection d) g).re := by
  simp [exponentWeight, realDirection, Complex.exp_re, Complex.mul_im, Real.exp_pos]

private theorem exponentWeight_smul_real (d : Fin B.length → ℝ) (z : ℂ)
    (g : Langlands.GeneralLinear N F) :
    exponentWeight B (z • realDirection d) g = exponentWeight B (realDirection d) g ^ z := by
  simp only [exponentWeight, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, mul_comm z]
  · simp [realDirection, Complex.mul_im, Real.pi_pos]
  · simp [realDirection, Complex.mul_im, Real.pi_pos.le]

private theorem rightDerivative_exponentWeight_smul_real (d : Fin B.length → ℝ) (z : ℂ)
    (X : Matrix (Fin N) (Fin N) ℝ) (g : Langlands.GeneralLinear N ℝ) :
    rightDerivative (matrixModel ℝ N) X (exponentWeight B (z • realDirection d)) g =
      (exponentWeight B (z • realDirection d) g) *
        (z * (rightDerivative (matrixModel ℝ N) X (exponentWeight B (realDirection d)) g /
          exponentWeight B (realDirection d) g)) := by
  let w := exponentWeight B (realDirection d) (F := ℝ)
  let γ (x : ℝ) := g * matrixExpUnit N (x • X)
  have hγ : γ 0 = g := by simp [γ, matrixExpUnit_zero]
  have hw : w g ∈ Complex.slitPlane := Or.inl (exponentWeight_real_pos d g)
  have h := hasDerivAt_mul_matrixExpUnit_smul
    ((contMDiff_exponentWeight (F := ℝ) B (realDirection d)).of_le (mod_cast le_top)) g X
  have hc := (Complex.hasStrictDerivAt_cpow_const (c := z) hw).hasDerivAt
  have hz : HasDerivAt (fun x : ℝ => w (γ x) ^ z)
      ((z * w g ^ (z - 1)) * rightDerivative (matrixModel ℝ N) X w g) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [smul_eq_mul, mul_comm _ (z * w g ^ (z - 1)), Function.comp_apply, w, γ] using
      (hc.scomp_of_eq 0 h (congrArg w hγ.symm)).isLittleO
  have hzw := hasDerivAt_mul_matrixExpUnit_smul
    ((contMDiff_exponentWeight (F := ℝ) B (z • realDirection d)).of_le (mod_cast le_top)) g X
  have he : (fun x : ℝ => w (γ x) ^ z) = fun x => exponentWeight B (z • realDirection d) (γ x) :=
    funext fun x => (exponentWeight_smul_real d z (γ x)).symm
  rw [he] at hz
  rw [hzw.unique hz, exponentWeight_smul_real, Complex.cpow_sub z 1
    (exponentWeight_ne_zero (realDirection d) g), Complex.cpow_one]
  ring

private theorem rightDerivative_exponentWeight_smul (d : Fin B.length → ℂ) (z : ℂ)
    (X : Matrix (Fin N) (Fin N) ℝ) (g : Langlands.GeneralLinear N ℝ) :
    rightDerivative (matrixModel ℝ N) X (exponentWeight B (z • d)) g =
      exponentWeight B (z • d) g *
        (z * (rightDerivative (matrixModel ℝ N) X (exponentWeight B d) g /
          exponentWeight B d g)) := by
  let d₁ (i : Fin B.length) := (d i).re
  let d₂ (i : Fin B.length) := (d i).im
  have hd : d = realDirection d₁ + Complex.I • realDirection d₂ := by
    funext i
    simpa only [realDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
      using (Complex.re_add_im (d i)).symm
  have hprod (c : ℂ) : exponentWeight B (c • d) =
      fun h : Langlands.GeneralLinear N ℝ =>
        exponentWeight B (c • realDirection d₁) h *
          exponentWeight B ((c * Complex.I) • realDirection d₂) h := by
    funext h
    rw [hd, smul_add, smul_smul, exponentWeight_add]
  have hf (c : ℂ) :
      rightDerivative (matrixModel ℝ N) X (exponentWeight B (c • d)) g =
        exponentWeight B (c • d) g *
          (c * (rightDerivative (matrixModel ℝ N) X (exponentWeight B (realDirection d₁)) g /
              exponentWeight B (realDirection d₁) g +
            Complex.I *
              (rightDerivative (matrixModel ℝ N) X (exponentWeight B (realDirection d₂)) g /
                exponentWeight B (realDirection d₂) g))) := by
    rw [hprod c, RealPrincipalSeriesDuality.rightDerivative_mul_fun
      (contMDiff_exponentWeight B _) (contMDiff_exponentWeight B _),
      rightDerivative_exponentWeight_smul_real, rightDerivative_exponentWeight_smul_real]
    ring
  have h1 := hf 1
  simp only [one_smul, one_mul] at h1
  rw [hf z, h1, mul_div_cancel_left₀ _ (exponentWeight_ne_zero d g)]

private theorem transportedInducedLie_tmul_apply (π : Blocks ℝ B) (s d : Fin B.length → ℂ)
    (z : ℂ) (X : Matrix (Fin N) (Fin N) ℝ) (f : inducedKFinite π s)
    (g : Langlands.GeneralLinear N ℝ) :
    (transportedInducedLie B π s (s + z • d) (1 ⊗ₜ[ℝ] X) f).val g =
      rightDerivative (matrixModel ℝ N) X f.val g +
        z * ((rightDerivative (matrixModel ℝ N) X (exponentWeight B d) g /
          exponentWeight B d g) * f.val g) := by
  change exponentWeight B (s - (s + z • d)) g *
    (inducedLie π (s + z • d) (1 ⊗ₜ[ℝ] X)
      (changeExponents B π s (s + z • d) f)).val g = _
  have h₁ : s + z • d - s = z • d := by abel
  have h₂ : s - (s + z • d) = -(z • d) := by abel
  rw [h₂]
  have hcoe := kFiniteLie_one_tmul_apply_coe (inducedSpace π (s + z • d))
    (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X) X (changeExponents B π s (s + z • d) f)
  rw [show (inducedLie π (s + z • d) (1 ⊗ₜ[ℝ] X)
      (changeExponents B π s (s + z • d) f)).val =
      rightDerivative (matrixModel ℝ N) X
        (fun h => exponentWeight B (z • d) h * f.val h) by
    refine hcoe.trans ?_
    congr 1
    change (fun h => exponentWeight B (s + z • d - s) h * f.val h) = _
    rw [h₁]]
  rw [RealPrincipalSeriesDuality.rightDerivative_mul_fun
    (contMDiff_exponentWeight B (z • d)) f.2.1.1, rightDerivative_exponentWeight_smul,
    mul_add]
  simp only [← mul_assoc, exponentWeight_neg_mul, one_mul]
  ring

/-- The fixed compact coordinates express the Lie action as an affine function. -/
theorem compactExponentTransport : CompactExponentTransportStatement := by
  intro N B π s d z X
  have h (Y : Matrix (Fin N) (Fin N) ℝ) :
      transportedInducedLie B π s (s + z • d) (1 ⊗ₜ[ℝ] Y) =
        ((1 - z) • (inducedLie π s).toLinearMap + z • transportedInducedLie B π s (s + d))
          (1 ⊗ₜ[ℝ] Y) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext g
    have h₀ := kFiniteLie_one_tmul_apply_coe (inducedSpace π s)
      (fun _ hf => hf.1) (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
      (fun X _ hf => rightDerivative_mem_inducedSpace hf X) Y v
    change (transportedInducedLie B π s (s + z • d) (1 ⊗ₜ[ℝ] Y) v).val g =
      (1 - z) * (inducedLie π s (1 ⊗ₜ[ℝ] Y) v).val g +
        z * (transportedInducedLie B π s (s + d) (1 ⊗ₜ[ℝ] Y) v).val g
    have h₁ := transportedInducedLie_tmul_apply π s d 1 Y v g
    rw [one_smul, one_mul] at h₁
    rw [transportedInducedLie_tmul_apply, h₁]
    change (inducedLie π s (1 ⊗ₜ[ℝ] Y) v).val = _ at h₀
    rw [h₀]
    ring
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    have ht : a ⊗ₜ[ℝ] Y = a • (1 ⊗ₜ[ℝ] Y) := by
      simpa only [smul_eq_mul, mul_one] using (TensorProduct.smul_tmul' a (1 : ℂ) Y).symm
    rw [ht, map_smul, map_smul, h Y]
  | add X Y hX hY => rw [map_add, map_add, hX, hY]

end Langlands.NormalizedIntertwining.Archimedean
