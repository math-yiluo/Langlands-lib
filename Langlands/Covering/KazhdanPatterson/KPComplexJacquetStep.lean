import Langlands.Covering.KazhdanPatterson.KPComplexJacquetDivergence

/-!
# The first-order identity for the Jacquet functional

For `G` in the principal series of `kpComplexCharacterFamily k s` with `s` far enough in the
dominant region and a polynomial function `f` of the coordinates,
`∫ ē · f · (R(X) G)(w₀⁻¹ n) = ∫ ē · (q_X f - D_{v_X} f) · G(w₀⁻¹ n)`,
by the first-order formula and integration by parts along the vector field `v_X`.
See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Derivatives of the open-cell picture -/

theorem matrix_eq_sum_re_im (Y : M) :
    Y = ∑ a : Fin r, ∑ b : Fin r, ((Y a b).re • Matrix.single a b (1 : ℂ) +
      (Y a b).im • (Complex.I • Matrix.single a b (1 : ℂ))) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    Complex.real_smul]
  split_ifs
  · conv_lhs => rw [← Complex.re_add_im (Y a b)]
    ring
  · simp

theorem fderiv_nPic_eq_sum {f : G → ℂ} (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f)
    (x v : Coord r → ℂ) :
    fderiv ℝ (nPic f) x v = ∑ a : Fin r, ∑ b : Fin r,
      ((((nInvMat x * matOf v) a b).re : ℂ) *
          nPic (rightDerivative (matrixModel ℂ r) (Matrix.single a b (1 : ℂ)) f) x +
        (((nInvMat x * matOf v) a b).im : ℂ) *
          nPic (rightDerivative (matrixModel ℂ r) (Complex.I • Matrix.single a b (1 : ℂ)) f) x) := by
  set Y := nInvMat x * matOf v with hYdef
  have hY : rightDerivative (matrixModel ℂ r) Y f (weylLong r ℂ * unip x) =
      fderiv ℝ (nPic f) x v := by
    rw [rightDerivative_eq_fderiv hf, fderiv_nPic_apply hf, Units.val_mul, unip_val, hYdef,
      mul_assoc, ← mul_assoc (unipMat x), unipMat_mul_nInvMat, one_mul]
  rw [← hY]
  conv_lhs => rw [matrix_eq_sum_re_im Y]
  simp only [nPic]
  rw [show (∑ a : Fin r, ∑ b : Fin r, ((Y a b).re • Matrix.single a b (1 : ℂ) +
      (Y a b).im • (Complex.I • Matrix.single a b (1 : ℂ)))) =
      ∑ ab ∈ (Finset.univ : Finset (Fin r × Fin r)), ((Y ab.1 ab.2).re •
        Matrix.single ab.1 ab.2 (1 : ℂ) + (Y ab.1 ab.2).im • (Complex.I •
          Matrix.single ab.1 ab.2 (1 : ℂ))) by
    rw [← Finset.univ_product_univ, Finset.sum_product]]
  have hlin : ∀ (s : Finset (Fin r × Fin r)) (Z : Fin r × Fin r → M),
      rightDerivative (matrixModel ℂ r) (∑ ab ∈ s, Z ab) f =
        ∑ ab ∈ s, rightDerivative (matrixModel ℂ r) (Z ab) f := by
    intro s Z
    classical
    induction s using Finset.induction_on with
    | empty => funext g; simp [rightDerivative]
    | insert ab s hab ih => rw [Finset.sum_insert hab, Finset.sum_insert hab,
        rightDerivative_add_left, ih]
  rw [hlin, Finset.sum_apply, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rightDerivative_add_left, rightDerivative_smul_left, rightDerivative_smul_left]
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]

/-! ### Polynomial membership -/

theorem nInvMat_mul_matOf_mem (v : Coord r → ℂ) (a b : Fin r) :
    (fun x => (nInvMat x * matOf v) a b) ∈ wS r r := by
  have h : (fun x => (nInvMat x * matOf v) a b) =
      ∑ c : Fin r, (nInv false a c) * (fun _ => matOf v c b) := by
    funext x
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, nInvMat, evalMat_apply]
  rw [h]
  refine Submodule.sum_mem _ fun c _ => ?_
  have h1 := weightSpace_mono _ (show ((c : ℤ) - a + 0) ≤ r by have := c.isLt; omega)
    (isWMat_nInv false a c)
  have h2 := mul_mem_weightSpace _ h1 (const_mem_weightSpace (coordHt (r := r)) (matOf v c b)
    (le_refl (0 : ℤ)))
  simpa using h2

theorem conjMat_entry_mem {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) (i j : Fin r) :
    (fun x => conjMat X x i j) ∈ wS r ((j : ℤ) - i + δ) := by
  have h := isWMat_conjHat hX i j
  convert h using 1
  funext x
  rw [← evalMat_conjHat, evalMat_apply]

theorem charDeriv_upperMat_mem {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) (k : Fin r → ℤ)
    (s : Fin r → ℂ) : (fun x => charDeriv k s (upperMat X x)) ∈ wS r δ := by
  have hdiag : ∀ i : Fin r, (fun x => upperMat X x i i) ∈ wS r δ := by
    intro i
    have h := conjMat_entry_mem hX i.rev i.rev
    simp only [sub_self, zero_add] at h
    convert h using 1
    funext x
    rw [upperMat_apply]
    simp [suPart]
  unfold charDeriv
  have hsum := Submodule.sum_mem (wS r δ) (t := Finset.univ) (fun i _ =>
    (wS r δ).add_mem ((wS r δ).smul_mem (2 * (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))))
      (re_mem_wS (hdiag i)))
      ((wS r δ).smul_mem (Complex.I * (k i : ℂ)) (im_mem_wS (hdiag i))))
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem divTerm_mem {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) :
    (fun x => divTerm X x) ∈ wS r δ := by
  unfold divTerm
  have hd : ∀ i : Fin r, (fun x => conjMat X x i i) ∈ wS r δ := fun i => by
    simpa using conjMat_entry_mem hX i i
  have hsum := Submodule.sum_mem (wS r δ) (t := Finset.univ) fun c _ =>
    Submodule.sum_mem (wS r δ) (t := Finset.univ) fun d _ =>
      (show (fun x => if c < d then conjMat X x d d - conjMat X x c c else 0) ∈ wS r δ by
        split_ifs
        · exact (wS r δ).sub_mem (hd d) (hd c)
        · exact (wS r δ).zero_mem)
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply]

theorem phaseRate_vField_mem {δ : ℤ} {X : M} (hX : IsWMat δ (constMat X)) :
    (fun x => phaseRate (vField X x)) ∈ wS r (1 + δ) := by
  have hadj : (fun x => adjSum (vField X x)) ∈ wS r (1 + δ) := by
    unfold adjSum
    have hsum := Submodule.sum_mem (wS r (1 + δ)) (t := Finset.univ) fun p _ =>
      (show (fun x => if (p.1.2 : ℕ) = p.1.1 + 1 then vField X x p else 0) ∈ wS r (1 + δ) by
        split_ifs with h
        · have := vField_mem_wS hX p
          have hp : (coordHt p : ℤ) = 1 := by simp only [coordHt]; push_cast; omega
          rwa [hp] at this
        · exact (wS r _).zero_mem)
    convert hsum using 1
    funext x
    simp only [Finset.sum_apply]
  have h := (wS r (1 + δ)).smul_mem (-(4 * (Real.pi : ℂ)) * Complex.I) (re_mem_wS hadj)
  convert h using 1
  funext x
  simp only [phaseRate, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- The multiplier of the first-order identity. -/
def qMul (k : Fin r → ℤ) (s : Fin r → ℂ) (X : M) (x : Coord r → ℂ) : ℂ :=
  charDeriv k s (upperMat X x) - divR (vField X) x - phaseRate (vField X x)

theorem qMul_mem {δ : ℕ} {X : M} (hX : IsWMat δ (constMat X)) (k : Fin r → ℤ) (s : Fin r → ℂ) :
    (fun x => qMul k s X x) ∈ wS r (1 + δ) := by
  have h1 := weightSpace_mono _ (show (δ : ℤ) ≤ 1 + δ by omega) (charDeriv_upperMat_mem hX k s)
  have h2 := weightSpace_mono _ (show (δ : ℤ) ≤ 1 + δ by omega)
    ((wS r δ).smul_mem (2 : ℂ) (re_mem_wS (divTerm_mem hX)))
  have h3 := phaseRate_vField_mem hX
  have h := (wS r _).sub_mem ((wS r _).sub_mem h1 h2) h3
  convert h using 1
  funext x
  simp only [qMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, divR_vField]

/-! ### Integrability -/

theorem IsDeep.mono {L L' : ℝ} (h : L ≤ L') {s : Fin r → ℂ} (hs : IsDeep L' s) : IsDeep L s :=
  fun i j hij => lt_of_le_of_lt h (hs i j hij)

theorem integrable_mul_fderiv_nPic {n : ℕ} (k : Fin (n + 1) → ℤ) {s : Fin (n + 1) → ℂ} {W : ℕ}
    (hs : IsDeep (((W + (n + 1) : ℕ) : ℝ) / 2) s)
    {F : Langlands.GeneralLinear (n + 1) ℂ → ℂ}
    (hF : F ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
    {g : PolyFun (n + 1)} (hg : g ∈ wS (n + 1) W) (v : Coord (n + 1) → ℂ) :
    Integrable (fun x => g x * fderiv ℝ (nPic F) x v) (coordMeasure (n + 1)) := by
  simp_rw [fderiv_nPic_eq_sum hF.1, Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have hY := nInvMat_mul_matOf_mem v a b
  have hre := mul_mem_weightSpace _ hg (re_mem_wS hY)
  have him := mul_mem_weightSpace _ hg (im_mem_wS hY)
  have hre' : (g * fun x => (((nInvMat x * matOf v) a b).re : ℂ)) ∈ wS (n + 1) ((W + (n + 1) : ℕ) : ℤ) := by
    push_cast; exact hre
  have him' : (g * fun x => (((nInvMat x * matOf v) a b).im : ℂ)) ∈ wS (n + 1) ((W + (n + 1) : ℕ) : ℤ) := by
    push_cast; exact him
  have i1 := integrable_mul_nPic k hs
    (rightDerivative_mem_principalSeries _ hF (Matrix.single a b (1 : ℂ))) hre'
  have i2 := integrable_mul_nPic k hs
    (rightDerivative_mem_principalSeries _ hF (Complex.I • Matrix.single a b (1 : ℂ))) him'
  refine (i1.add i2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

theorem integrable_mul_fderiv_nPic_field {n : ℕ} (k : Fin (n + 1) → ℤ) {s : Fin (n + 1) → ℂ}
    {W W₂ : ℕ} (hs : IsDeep (((W + W₂ + (n + 1) : ℕ) : ℝ) / 2) s)
    {F : Langlands.GeneralLinear (n + 1) ℂ → ℂ}
    (hF : F ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
    {f : PolyFun (n + 1)} (hf : f ∈ wS (n + 1) W)
    {y : (Coord (n + 1) → ℂ) → (Coord (n + 1) → ℂ)} (hy : ∀ p, (fun x => y x p) ∈ wS (n + 1) W₂) :
    Integrable (fun x => f x * fderiv ℝ (nPic F) x (y x)) (coordMeasure (n + 1)) := by
  have hexp : (fun x => f x * fderiv ℝ (nPic F) x (y x)) = fun x => ∑ p,
      ((fun z => ((y z p).re : ℂ) * f z) x * fderiv ℝ (nPic F) x (basisVec p) +
        (fun z => ((y z p).im : ℂ) * f z) x * fderiv ℝ (nPic F) x (Complex.I • basisVec p)) := by
    funext x
    rw [clm_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hexp]
  refine integrable_finsetSum _ fun p _ => ?_
  have e : ((W + W₂ : ℕ) : ℤ) = (W₂ : ℤ) + W := by push_cast; ring
  have h1 : (fun z => ((y z p).re : ℂ) * f z) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
    rw [e]; exact mul_mem_weightSpace _ (re_mem_wS (hy p)) hf
  have h2 : (fun z => ((y z p).im : ℂ) * f z) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
    rw [e]; exact mul_mem_weightSpace _ (im_mem_wS (hy p)) hf
  exact (integrable_mul_fderiv_nPic k hs hF h1 _).add (integrable_mul_fderiv_nPic k hs hF h2 _)

theorem vField_mem_wS_crude {δ : ℕ} {X : M} (hX : IsWMat δ (constMat X)) (p : Coord r) :
    (fun x => vField X x p) ∈ wS r ((r + δ : ℕ) : ℤ) := by
  refine weightSpace_mono _ ?_ (vField_mem_wS hX p)
  have : coordHt p ≤ r := by simp only [coordHt]; have := p.1.2.isLt; omega
  push_cast; omega

/-- **The first-order identity.** -/
theorem jac_mul_nPic_rightDerivative {n : ℕ} (k : Fin (n + 1) → ℤ) {s : Fin (n + 1) → ℂ}
    {W δ : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hX : IsWMat δ (constMat X))
    (hs : IsDeep (((W + 2 * (n + 1) + δ : ℕ) : ℝ) / 2) s)
    {F : Langlands.GeneralLinear (n + 1) ℂ → ℂ}
    (hF : F ∈ principalSeries ℂ (n + 1) (kpComplexCharacterFamily k s))
    {f : PolyFun (n + 1)} (hf : f ∈ wS (n + 1) W) :
    jac (fun x => f x * nPic (rightDerivative (matrixModel ℂ (n + 1)) X F) x) =
      jac (fun x => (qMul k s X x * f x - fderiv ℝ f x (vField X x)) * nPic F x) := by
  set W₂ : ℕ := (n + 1) + δ with hW₂
  have hy : ∀ p, (fun x => vField X x p) ∈ wS (n + 1) (W₂ : ℤ) := fun p => vField_mem_wS_crude hX p
  have hs₁ : IsDeep (((W + W₂ + (n + 1) : ℕ) : ℝ) / 2) s :=
    hs.mono (by rw [hW₂]; push_cast; linarith)
  have hs₂ : IsDeep (((W + W₂ : ℕ) : ℝ) / 2) s :=
    hs.mono (by rw [hW₂]; push_cast; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hcU : (fun x => f x * charDeriv k s (upperMat X x)) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
    have := mul_mem_weightSpace _ hf (charDeriv_upperMat_mem hX k s)
    exact weightSpace_mono _ (by rw [hW₂]; push_cast; omega) this
  have iA := integrable_mul_nPic k hs₂ hF hcU
  have iB := integrable_mul_fderiv_nPic_field k hs₁ hF hf hy
  -- the integration by parts
  have hIBP := jac_mul_fderiv_field (W₁ := W) (W₂ := W₂) hf hy (differentiable_nPic hF.1)
    (fun g hg => by
      have := integrable_mul_nPic k hs₂ hF (show g ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) by
        push_cast; exact hg)
      exact this)
    (fun g hg v => integrable_mul_fderiv_nPic k hs₁ hF
      (show g ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) by push_cast; exact hg) v)
  -- the remaining integrand
  have hC : (fun x => fderiv ℝ f x (vField X x) + f x * divR (vField X) x +
      phaseRate (vField X x) * f x) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
    have h1 : (fun x => fderiv ℝ f x (vField X x)) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
      have := fieldDeriv_mem_weightSpace (coordHt (r := n + 1)) (vField X) δ
        (fun e => vField_mem_wS hX e) hf
      exact weightSpace_mono _ (by rw [hW₂]; push_cast; omega) this
    have h2 : (fun x => f x * divR (vField X) x) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
      have hd : (fun x => divR (vField X) x) ∈ wS (n + 1) δ := by
        have := (wS (n + 1) δ).smul_mem (2 : ℂ) (re_mem_wS (divTerm_mem hX))
        convert this using 1
        funext x; simp [divR_vField]
      exact weightSpace_mono _ (by rw [hW₂]; push_cast; omega) (mul_mem_weightSpace _ hf hd)
    have h3 : (fun x => phaseRate (vField X x) * f x) ∈ wS (n + 1) ((W + W₂ : ℕ) : ℤ) := by
      have := mul_mem_weightSpace _ (phaseRate_vField_mem hX) hf
      exact weightSpace_mono _ (by rw [hW₂]; push_cast; omega) this
    exact (wS _ _).add_mem ((wS _ _).add_mem h1 h2) h3
  have iC := integrable_mul_nPic k hs₂ hF hC
  -- assemble
  have hsplit : (fun x => f x * nPic (rightDerivative (matrixModel ℂ (n + 1)) X F) x) =
      (fun x => f x * charDeriv k s (upperMat X x) * nPic F x) +
        fun x => f x * fderiv ℝ (nPic F) x (vField X x) := by
    funext x
    rw [Pi.add_apply, nPic_rightDerivative hF X x]
    simp only [vField]
    ring
  rw [hsplit, jac_add iA iB iA.aestronglyMeasurable iB.aestronglyMeasurable, hIBP]
  have hcomb : (fun x => (qMul k s X x * f x - fderiv ℝ f x (vField X x)) * nPic F x) =
      (fun x => f x * charDeriv k s (upperMat X x) * nPic F x) +
        (fun x => (-1 : ℂ) * ((fderiv ℝ f x (vField X x) + f x * divR (vField X) x +
          phaseRate (vField X x) * f x) * nPic F x)) := by
    funext x
    simp only [Pi.add_apply, qMul]
    ring
  rw [hcomb, jac_add iA (iC.const_mul (-1)) iA.aestronglyMeasurable
    (iC.const_mul (-1)).aestronglyMeasurable]
  congr 1
  unfold jac
  rw [← integral_neg]
  congr 1
  funext x
  ring

end Langlands.KazhdanPatterson.SeminormBound
