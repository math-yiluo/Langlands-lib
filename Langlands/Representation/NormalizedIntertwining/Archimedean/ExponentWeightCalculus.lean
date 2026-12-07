import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange

/-!
# Exponent weights, right derivatives and changes of exponents

The logarithms `blockLog` of the exponent weights `exponentWeight` of the module
`Archimedean.CompactWeights`, the right derivatives of products, exponentials and exponent
weights, and the interaction of `changeExponents` with the action of `K` and with the right
derivatives: `inducedLie_changeExponents` writes the right derivative after a change of
exponents as an affine function of the exponents. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

/-! ### Logarithms of the exponent weights -/

/-- The logarithm of the exponent weight of the `l`-th coordinate vector `e_l`:
`exponentWeight B d = exp (∑_l d_l · blockLog B l)`. -/
def blockLog (l : Fin B.length) (g : GeneralLinear N F) : ℂ :=
  (Real.log (exponentWeight B (Pi.single l 1) g).re : ℂ)

theorem exists_exponentWeight_single_eq (l : Fin B.length) (g : GeneralLinear N F) :
    ∃ r : ℝ, exponentWeight B (Pi.single l 1) g = (Real.exp r : ℂ) := by
  unfold exponentWeight
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact ⟨_, (Complex.ofReal_exp _).symm⟩

theorem exponentWeight_single_re_pos (l : Fin B.length) (g : GeneralLinear N F) :
    0 < (exponentWeight B (Pi.single l 1) g).re := by
  obtain ⟨r, hr⟩ := exists_exponentWeight_single_eq B l g
  rw [hr, Complex.ofReal_re]
  exact Real.exp_pos r

theorem exponentWeight_eq_exp (d : Fin B.length → ℂ) (g : GeneralLinear N F) :
    exponentWeight B d g = Complex.exp (∑ l, blockLog B l g * d l) := by
  unfold blockLog exponentWeight
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.exp_ofReal_re, Real.log_exp]

theorem exponentWeight_add (d d' : Fin B.length → ℂ) (g : GeneralLinear N F) :
    exponentWeight B (d + d') g = exponentWeight B d g * exponentWeight B d' g := by
  simp only [exponentWeight_eq_exp, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

theorem exponentWeight_zero (g : GeneralLinear N F) : exponentWeight B 0 g = 1 := by
  simp [exponentWeight_eq_exp]

theorem contMDiff_blockLog (l : Fin B.length) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (blockLog B l : GeneralLinear N F → ℂ) := by
  have hψ : ContDiffOn ℝ ∞ (fun z : ℂ => ((Real.log z.re : ℝ) : ℂ)) {z | 0 < z.re} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiffOn_log.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz.ne')
  exact (contMDiffOn_iff_contDiffOn.mpr hψ).comp_contMDiff
    (contMDiff_exponentWeight B (Pi.single l 1)) (exponentWeight_single_re_pos B l)

/-! ### Right derivatives of products and exponentials -/

omit [RCLike F] in
variable {B} in
private theorem contMDiff_mul_functions' [RCLike F] {w f : GeneralLinear N F → ℂ}
    (hw : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (w * f) :=
  (contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2)).contMDiff.comp
    (hw.prodMk_space hf)

/-- The chain rule for the right derivative of `exp ∘ L`. -/
theorem rightDerivative_exp_comp {L : GeneralLinear N F → ℂ}
    (hL : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ L) (X : Matrix (Fin N) (Fin N) F)
    (g : GeneralLinear N F) :
    rightDerivative (matrixModel F N) X (fun h => Complex.exp (L h)) g =
      Complex.exp (L g) * rightDerivative (matrixModel F N) X L g := by
  have hE : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun h => Complex.exp (L h)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff.comp hL
  rw [rightDerivative_eq_fderiv_mul_left hE, rightDerivative_eq_fderiv_mul_left hL]
  have hev : (fun y : Matrix (Fin N) (Fin N) F =>
      unitsExtension (fun h => Complex.exp (L h)) ((g : Matrix (Fin N) (Fin N) F) * y)) =ᶠ[nhds 1]
      fun y => Complex.exp (unitsExtension L ((g : Matrix (Fin N) (Fin N) F) * y)) := by
    have hopen : IsOpen {y : Matrix (Fin N) (Fin N) F |
        IsUnit ((g : Matrix (Fin N) (Fin N) F) * y)} :=
      (isOpen_setOf_isUnit_matrix (F := F) (N := N)).preimage (continuous_const.mul continuous_id)
    filter_upwards [hopen.mem_nhds (by simp)] with y hy
    simp [unitsExtension, hy]
  rw [hev.fderiv_eq, ((differentiableAt_unitsExtension_mul_left hL g).hasFDerivAt.cexp).fderiv]
  simp [unitsExtension_val]

/-- The right derivative is additive over finite sums of smooth functions. -/
theorem rightDerivative_sum_of_contMDiff {ι : Type*} (s : Finset ι)
    (f : ι → GeneralLinear N F → ℂ)
    (hf : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (f i)) (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X (fun g => ∑ i ∈ s, f i g) =
      fun g => ∑ i ∈ s, rightDerivative (matrixModel F N) X (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := rightDerivative_smul (contMDiff_const (c := (0 : ℂ)) (I := matrixModel F N)) 0 X
    simp only [zero_smul] at h0
    simp only [Finset.sum_empty]
    exact h0
  | insert a s ha ih =>
    have hs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => ∑ i ∈ s, f i g) :=
      contMDiff_finsetSum fun i _ => hf i
    have he : (fun g => ∑ i ∈ insert a s, f i g) = f a + fun g => ∑ i ∈ s, f i g := by
      funext g
      simp [Finset.sum_insert ha]
    rw [he, rightDerivative_add (hf a) hs X, ih]
    funext g
    simp [Finset.sum_insert ha]

/-- The right derivative of an exponent weight:
`R(X) w_d = w_d · ∑_l d_l R(X)(blockLog B l)`. -/
theorem rightDerivative_exponentWeight (d : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F)
    (g : GeneralLinear N F) :
    rightDerivative (matrixModel F N) X (exponentWeight B d) g =
      exponentWeight B d g *
        ∑ l, d l * rightDerivative (matrixModel F N) X (blockLog B l) g := by
  have hterm : ∀ l, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun h : GeneralLinear N F => blockLog B l h * d l) := fun l =>
    (contDiff_mul.comp (contDiff_id.prodMk contDiff_const) :
      ContDiff ℝ ∞ fun z : ℂ => z * d l).contMDiff.comp (contMDiff_blockLog B l)
  have hL : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun h : GeneralLinear N F => ∑ l, blockLog B l h * d l) :=
    contMDiff_finsetSum fun l _ => hterm l
  have hw : (exponentWeight B d : GeneralLinear N F → ℂ) =
      fun h => Complex.exp (∑ l, blockLog B l h * d l) :=
    funext fun h => exponentWeight_eq_exp B d h
  have hterm' : ∀ l, rightDerivative (matrixModel F N) X
      (fun h : GeneralLinear N F => blockLog B l h * d l) g =
        d l * rightDerivative (matrixModel F N) X (blockLog B l) g := by
    intro l
    have hs : (fun h : GeneralLinear N F => blockLog B l h * d l) = d l • blockLog B l := by
      funext h
      simp [mul_comm]
    rw [hs, rightDerivative_smul (contMDiff_blockLog B l)]
    rfl
  rw [hw, rightDerivative_exp_comp hL,
    rightDerivative_sum_of_contMDiff Finset.univ (fun l h => blockLog B l h * d l) hterm X]
  simp only [hterm']

/-! ### Changing the inducing exponents -/

variable {B}

theorem changeExponents_coe (π : Blocks F B) (s t : Fin B.length → ℂ)
    (f : inducedKFinite π s) :
    ((changeExponents B π s t f : inducedKFinite π t) : GeneralLinear N F → ℂ) =
      exponentWeight B (t - s) * f.val :=
  rfl

theorem inducedLie_one_tmul_coe (π : Blocks F B) (s : Fin B.length → ℂ)
    (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π s) :
    ((inducedLie π s (1 ⊗ₜ X) f : inducedKFinite π s) : GeneralLinear N F → ℂ) =
      rightDerivative (matrixModel F N) X f :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ X f

theorem changeExponents_changeExponents (π : Blocks F B) (s t u : Fin B.length → ℂ)
    (f : inducedKFinite π s) :
    changeExponents B π t u (changeExponents B π s t f) = changeExponents B π s u f := by
  apply Subtype.ext
  funext g
  change exponentWeight B (u - t) g * (exponentWeight B (t - s) g * f.val g) =
    exponentWeight B (u - s) g * f.val g
  rw [← mul_assoc, ← exponentWeight_add]
  congr 2
  abel

theorem changeExponents_self (π : Blocks F B) (s : Fin B.length → ℂ)
    (f : inducedKFinite π s) : changeExponents B π s s f = f := by
  apply Subtype.ext
  funext g
  change exponentWeight B (s - s) g * f.val g = f.val g
  rw [sub_self, exponentWeight_zero, one_mul]

/-- An element of `K` given as a unitary matrix. -/
def unitaryToCompact (q : Matrix.unitaryGroup (Fin N) F) : unitaryCompact F N :=
  compactUnit N q

theorem changeExponents_inducedRep (π : Blocks F B) (s t : Fin B.length → ℂ)
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    changeExponents B π s t (inducedRep π s q f) =
      inducedRep π t q (changeExponents B π s t f) :=
  changeExponents_inducedRep_of_unitary B q f

theorem compactRestriction_inducedRep' (π : Blocks F B) (s : Fin B.length → ℂ)
    (q : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) (k : unitaryCompact F N) :
    compactRestriction (inducedRep π s q f) k =
      compactRestriction f (k * unitaryToCompact q) :=
  compactRestriction_inducedRep B q f k

/-- The correction term of the right derivative after a change of exponents: multiplication
by `R(X)(blockLog B l)`, realized through `changeExponents`. -/
def exponentCorrection (π : Blocks F B) (s : Fin B.length → ℂ) (l : Fin B.length)
    (X : Matrix (Fin N) (Fin N) F) : inducedKFinite π s →ₗ[ℂ] inducedKFinite π s :=
  changeExponents B π (s + Pi.single l 1) s ∘ₗ inducedLie π (s + Pi.single l 1) (1 ⊗ₜ X) ∘ₗ
    changeExponents B π s (s + Pi.single l 1) - inducedLie π s (1 ⊗ₜ X)

private theorem rightDerivative_exponentWeight_mul (π : Blocks F B) {s : Fin B.length → ℂ}
    (d : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π s) :
    rightDerivative (matrixModel F N) X (exponentWeight B d * f.val) =
      fun g => exponentWeight B d g * (rightDerivative (matrixModel F N) X f g +
        (∑ l, d l * rightDerivative (matrixModel F N) X (blockLog B l) g) * f.val g) := by
  rw [rightDerivative_mul_functions (contMDiff_exponentWeight B d) f.2.1.1]
  funext g
  simp only [Pi.add_apply, Pi.mul_apply, rightDerivative_exponentWeight]
  ring

theorem exponentCorrection_coe (π : Blocks F B) (s : Fin B.length → ℂ) (l : Fin B.length)
    (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π s) :
    ((exponentCorrection π s l X f : inducedKFinite π s) : GeneralLinear N F → ℂ) =
      rightDerivative (matrixModel F N) X (blockLog B l) * f.val := by
  funext g
  have h1 : (exponentCorrection π s l X f).val g =
      (changeExponents B π (s + Pi.single l 1) s
        (inducedLie π (s + Pi.single l 1) (1 ⊗ₜ X)
          (changeExponents B π s (s + Pi.single l 1) f))).val g -
        (inducedLie π s (1 ⊗ₜ X) f).val g := by
    simp only [exponentCorrection, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub,
      Pi.sub_apply]
  rw [h1, changeExponents_coe, inducedLie_one_tmul_coe, changeExponents_coe,
    inducedLie_one_tmul_coe, add_sub_cancel_left, rightDerivative_exponentWeight_mul]
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← exponentWeight_add, show s - (s + Pi.single l 1) + Pi.single l 1 = 0 by abel,
    exponentWeight_zero, one_mul]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- The right derivative after a change of exponents:
`R(X) (w_{t-s} f) = w_{t-s} (R(X) f + ∑_l (t_l - s_l) R(X)(blockLog B l) f)`. -/
theorem inducedLie_changeExponents (π : Blocks F B) (s t : Fin B.length → ℂ)
    (X : Matrix (Fin N) (Fin N) F) (f : inducedKFinite π s) :
    inducedLie π t (1 ⊗ₜ X) (changeExponents B π s t f) =
      changeExponents B π s t (inducedLie π s (1 ⊗ₜ X) f +
        ∑ l, (t l - s l) • exponentCorrection π s l X f) := by
  apply Subtype.ext
  funext g
  rw [inducedLie_one_tmul_coe, changeExponents_coe, changeExponents_coe,
    rightDerivative_exponentWeight_mul]
  simp only [Pi.mul_apply, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, inducedLie_one_tmul_coe,
    exponentCorrection_coe, Pi.sub_apply]
  rw [Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Langlands.NormalizedIntertwining.Archimedean
