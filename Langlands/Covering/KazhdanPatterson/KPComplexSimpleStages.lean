import Langlands.Covering.KazhdanPatterson.KPComplexRegularizedTate
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Representation.Archimedean.ComplexSwapJacquetDecay

/-!
# The Jacquet integral of `GL_r(ℂ)` in stages through a simple reflection

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Langlands.KazhdanPatterson.SimpleStages

open Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean (complexStandardMeasure complexStandardCharacter)
open Langlands.LocalFactor.ComplexTate (traceChar)
open Langlands.Archimedean.ComplexSwapJacquet (chart chart_val ne_of_val_eq_succ)

variable {r : ℕ} {i j : Fin r}

/-! ## The measure and the character -/

theorem complexStandardMeasure_measure :
    complexStandardMeasure.measure = Langlands.LocalFactor.ComplexTate.measure := by
  ext s _
  change ((2 : NNReal) • (volume : Measure ℂ)) s = ((2 : ENNReal) • (volume : Measure ℂ)) s
  simp [ENNReal.smul_def]

theorem conj_complexStandardCharacter (z : ℂ) :
    conj ((complexStandardCharacter z : Circle) : ℂ) = traceChar (-z) := by
  change conj ((Real.fourierChar (Algebra.trace ℝ ℂ z) : Circle) : ℂ) = _
  rw [Real.fourierChar_apply, Algebra.trace_complex_apply, ← Complex.exp_conj, traceChar]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.neg_re]
  push_cast
  ring

/-! ## The factorization `w₀ = (w₀ τ) τ` -/

/-- The cofactor `w₀ τ` of `τ = (i j)` in the long element `w₀`. -/
def cofactor (i j : Fin r) : Equiv.Perm (Fin r) := Fin.revPerm * Equiv.swap i j

theorem cofactor_mul_swap (i j : Fin r) : cofactor i j * Equiv.swap i j = Fin.revPerm := by
  rw [cofactor, mul_assoc, Equiv.swap_mul_self, mul_one]

theorem inversionCount_cofactor (hj : (j : ℕ) = i + 1) :
    permutationInversionCount r (cofactor i j * Equiv.swap i j) =
      permutationInversionCount r (cofactor i j) +
        permutationInversionCount r (Equiv.swap i j) := by
  have hk : i.val + 1 = j.val := hj.symm
  have hrev : (Fin.revPerm : Equiv.Perm (Fin r)) j < Fin.revPerm i := by
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    exact Fin.lt_def.mpr (by omega)
  have h := permutationInversionCount_mul_simpleReflection hk hrev
  have h1 := permutationInversionCount_simpleReflection (n := r) hk
  simp only [simpleReflection] at h h1
  rw [cofactor_mul_swap, h1, cofactor]
  omega

theorem cofactor_apply_i (hj : (j : ℕ) = i + 1) : (cofactor i j i : ℕ) = r - 1 - j := by
  simp [cofactor, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem cofactor_apply_j (hj : (j : ℕ) = i + 1) : (cofactor i j j : ℕ) = r - 1 - i := by
  simp [cofactor, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem cofactor_apply_j_eq (hj : (j : ℕ) = i + 1) :
    (cofactor i j j : ℕ) = cofactor i j i + 1 := by
  rw [cofactor_apply_i hj, cofactor_apply_j hj]
  have := j.2
  omega

theorem isInversionRoot_cofactor_mul_swap_iff (a b : Fin r) :
    IsInversionRoot (cofactor i j * Equiv.swap i j) (a, b) ↔ a < b := by
  rw [cofactor_mul_swap]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    change (Fin.revPerm : Equiv.Perm (Fin r)).symm b < (Fin.revPerm : Equiv.Perm (Fin r)).symm a
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact h

/-! ## The root of `τ` -/

theorem isInversionRoot_swap_iff (hj : (j : ℕ) = i + 1) (a b : Fin r) :
    IsInversionRoot (Equiv.swap i j) (a, b) ↔ a = i ∧ b = j := by
  constructor
  · rintro ⟨hab, h⟩
    dsimp only at hab h
    simp only [Equiv.swap_inv, Equiv.swap_apply_def] at h
    rw [Fin.lt_def] at hab
    split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨Fin.lt_def.mpr ?_, ?_⟩
    · dsimp only
      omega
    simp only [Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def]
    omega

/-- The root `(i, j)` of `τ = (i j)`. -/
def root (hj : (j : ℕ) = i + 1) : InversionRoot (Equiv.swap i j) :=
  ⟨(i, j), (isInversionRoot_swap_iff hj i j).mpr ⟨rfl, rfl⟩⟩

theorem eq_root (hj : (j : ℕ) = i + 1) (p : InversionRoot (Equiv.swap i j)) : p = root hj := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  obtain ⟨rfl, rfl⟩ := (isInversionRoot_swap_iff hj a b).mp h
  rfl

/-- The root of `τ` is unique. -/
@[reducible] def rootUnique (hj : (j : ℕ) = i + 1) : Unique (InversionRoot (Equiv.swap i j)) where
  default := root hj
  uniq := eq_root hj

theorem inversionCoordinates_swap_symm_val (hj : (j : ℕ) = i + 1)
    (X : InversionRoot (Equiv.swap i j) → ℂ) :
    ((((inversionCoordinates (F := ℂ) (Equiv.swap i j)).symm X).val :
        Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.transvection i j (X (root hj)) := by
  ext a b
  rw [inversionCoordinates_symm_entry]
  have hij : i ≠ j := ne_of_val_eq_succ hj
  by_cases h : IsInversionRoot (Equiv.swap i j) (a, b)
  · have hroot := eq_root hj ⟨(a, b), h⟩
    obtain ⟨rfl, rfl⟩ := (isInversionRoot_swap_iff hj a b).mp h
    simp only [h, dite_true, hroot]
    simp [Matrix.transvection, hij]
  · simp only [h, dite_false]
    have hne : ¬(a = i ∧ b = j) := fun h' => h ((isInversionRoot_swap_iff hj a b).mpr h')
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      have : ¬(i = a ∧ j = a) := fun h' => hij (h'.1.trans h'.2.symm)
      simp [this]
    · simp only [hab, ite_false, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hab,
        Matrix.single_apply, zero_add]
      have : ¬(i = a ∧ j = b) := fun h' => hne ⟨h'.1.symm, h'.2.symm⟩
      simp [this]

/-! ## The stage coordinates -/

/-- The coordinates `(y, X) ↦ w₁ x(y) w₁⁻¹ n(X)` of `N`, `w₁ = w₀ τ`, in the coordinates of
`U ∩ w₀ U⁻ w₀⁻¹ = N`. -/
def stageMap (hj : (j : ℕ) = i + 1) (p : ℂ × (InversionRoot (cofactor i j) → ℂ)) :
    InversionRoot (cofactor i j * Equiv.swap i j) → ℂ :=
  inversionCoordinates (cofactor i j * Equiv.swap i j)
    (inversionProduct (inversionCount_cofactor hj)
      ((inversionCoordinates (F := ℂ) (Equiv.swap i j)).symm (fun _ => p.1))
      ((inversionCoordinates (cofactor i j)).symm p.2))

theorem measurePreserving_stageMap (hj : (j : ℕ) = i + 1) :
    MeasurePreserving (stageMap hj)
      (complexStandardMeasure.measure.prod
        (Measure.pi fun _ : InversionRoot (cofactor i j) => complexStandardMeasure.measure))
      (Measure.pi fun _ : InversionRoot (cofactor i j * Equiv.swap i j) =>
        complexStandardMeasure.measure) := by
  let := rootUnique hj
  have h1 : MeasurePreserving (fun y : ℂ => fun _ : InversionRoot (Equiv.swap i j) => y)
      complexStandardMeasure.measure
      (Measure.pi fun _ : InversionRoot (Equiv.swap i j) => complexStandardMeasure.measure) := by
    have h0 := (measurePreserving_funUnique complexStandardMeasure.measure
      (InversionRoot (Equiv.swap i j))).symm _
    convert h0 using 2 with y
    funext p
    simp [MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
  have h2 := h1.prod (MeasurePreserving.id
    (Measure.pi fun _ : InversionRoot (cofactor i j) => complexStandardMeasure.measure))
  have h3 := (inversionProduct_measurePreserving (inversionCount_cofactor hj)
    complexStandardMeasure.measure).comp h2
  convert h3 using 1
  funext p
  rfl


/-! ## The integrand in stage coordinates -/

/-- The superdiagonal sum `∑ₐ m_{a,a+1}`. -/
def superdiagonal (m : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∑ a : Fin r, ∑ b : Fin r, if (b : ℕ) = a + 1 then m a b else 0

/-- The integrand `ē(n) f(w⁻¹ n)` in the coordinates of `U ∩ w U⁻ w⁻¹`. -/
def stageIntegrand (w : Equiv.Perm (Fin r)) (f : Langlands.GeneralLinear r ℂ → ℂ)
    (x : InversionRoot w → ℂ) : ℂ :=
  conj ((complexStandardCharacter
      (∑ p : InversionRoot w, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ) *
    f ((GeneralLinear.permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm x).val)

theorem stageIntegrand_revPerm (f : Langlands.GeneralLinear r ℂ → ℂ) :
    stageIntegrand Fin.revPerm f = kpComplexCoordinateJacquetIntegrand f :=
  rfl

theorem sum_coordinates_eq_superdiagonal (w : Equiv.Perm (Fin r)) (x : InversionRoot w → ℂ) :
    (∑ p : InversionRoot w, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) =
      superdiagonal ((((inversionCoordinates (F := ℂ) w).symm x).val :
        Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
  classical
  have hm : ∀ p : InversionRoot w,
      x p = (((inversionCoordinates (F := ℂ) w).symm x).val : Matrix (Fin r) (Fin r) ℂ)
        p.1.1 p.1.2 := fun p =>
    (congrFun ((inversionCoordinates (F := ℂ) w).apply_symm_apply x) p).symm
  have hzero : ∀ a b : Fin r, ¬IsInversionRoot w (a, b) → (b : ℕ) = a + 1 →
      (((inversionCoordinates (F := ℂ) w).symm x).val : Matrix (Fin r) (Fin r) ℂ) a b = 0 := by
    intro a b h hab
    have hne : a ≠ b := fun h' => by rw [h'] at hab; omega
    rw [inversionCoordinates_symm_entry]
    simp [h, hne]
  set g : Fin r × Fin r → ℂ := fun q => if (q.2 : ℕ) = q.1 + 1 then
    (((inversionCoordinates (F := ℂ) w).symm x).val : Matrix (Fin r) (Fin r) ℂ) q.1 q.2
    else 0 with hg
  have h1 : (∑ p : InversionRoot w, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) =
      ∑ p : InversionRoot w, g p.1 :=
    Finset.sum_congr rfl fun p _ => by simp only [hg, ← hm p]
  have h2 : ∀ q : {q : Fin r × Fin r // ¬IsInversionRoot w q}, g q.1 = 0 := by
    intro q
    simp only [hg]
    split_ifs with h
    · exact hzero q.1.1 q.1.2 q.2 h
    · rfl
  rw [h1, superdiagonal, ← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype
    (IsInversionRoot w) g, Finset.sum_eq_zero (fun q _ => h2 q), add_zero]

theorem superdiagonal_add (A B : Matrix (Fin r) (Fin r) ℂ) :
    superdiagonal (A + B) = superdiagonal A + superdiagonal B := by
  simp only [superdiagonal, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem superdiagonal_single_mul {p q : Fin r} (hq : (q : ℕ) = p + 1) (y : ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    superdiagonal (Matrix.single p q y * A) = y * A q q := by
  rw [superdiagonal, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), Matrix.single_mul_apply_same]
    · intro b _ hb
      have hb' : ¬((b : ℕ) = p + 1) := fun h => hb (Fin.ext (by omega))
      simp [hb']
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
    simp
  · simp

theorem superdiagonal_transvection_mul {p q : Fin r} (hq : (q : ℕ) = p + 1) (y : ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    superdiagonal (Matrix.transvection p q y * A) = y * A q q + superdiagonal A := by
  rw [Matrix.transvection, add_mul, one_mul, superdiagonal_add, superdiagonal_single_mul hq,
    add_comm]

theorem permutation_conj_transvection (w : Equiv.Perm (Fin r)) (g : Langlands.GeneralLinear r ℂ)
    {a b : Fin r} {y : ℂ} (hg : (g : Matrix (Fin r) (Fin r) ℂ) = Matrix.transvection a b y) :
    ((permutation r ℂ w * g * (permutation r ℂ w)⁻¹ : Langlands.GeneralLinear r ℂ) :
        Matrix (Fin r) (Fin r) ℂ) = Matrix.transvection (w a) (w b) y := by
  have hw : ∀ c, w (w⁻¹ c) = c := fun c => w.apply_symm_apply c
  ext c d
  rw [permutation_conjugate_entry, hg]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Equiv.Perm.eq_inv_iff_eq, hw]

theorem inversionCoordinates_symm_diag (w : Equiv.Perm (Fin r)) (X : InversionRoot w → ℂ)
    (a : Fin r) :
    ((((inversionCoordinates (F := ℂ) w).symm X).val : Langlands.GeneralLinear r ℂ) :
      Matrix (Fin r) (Fin r) ℂ) a a = 1 := by
  have h : ¬IsInversionRoot w (a, a) := fun h => lt_irrefl a h.1
  rw [inversionCoordinates_symm_entry]
  simp [h]

theorem permutation_swap_inv_mul (hj : (j : ℕ) = i + 1) (y : ℂ) :
    (permutation r ℂ (Equiv.swap i j))⁻¹ *
        ((inversionCoordinates (F := ℂ) (Equiv.swap i j)).symm (fun _ => y)).val =
      chart i j hj y := by
  apply Units.ext
  rw [Units.val_mul, inversionCoordinates_swap_symm_val hj, chart_val, permutation_inv,
    permutation_coe, inv_inv]
  rfl

theorem stageMap_symm_val (hj : (j : ℕ) = i + 1) (p : ℂ × (InversionRoot (cofactor i j) → ℂ)) :
    ((inversionCoordinates (F := ℂ) (cofactor i j * Equiv.swap i j)).symm (stageMap hj p)).val =
      permutation r ℂ (cofactor i j) *
          ((inversionCoordinates (F := ℂ) (Equiv.swap i j)).symm (fun _ => p.1)).val *
        (permutation r ℂ (cofactor i j))⁻¹ *
          ((inversionCoordinates (F := ℂ) (cofactor i j)).symm p.2).val := by
  rw [stageMap, Homeomorph.symm_apply_apply, inversionProduct_val]

/-- The integrand of the Jacquet integral at the stage coordinates `(y, X)`. -/
theorem stageIntegrand_stageMap (hj : (j : ℕ) = i + 1) (f : Langlands.GeneralLinear r ℂ → ℂ)
    (y : ℂ) (X : InversionRoot (cofactor i j) → ℂ) :
    stageIntegrand (cofactor i j * Equiv.swap i j) f (stageMap hj (y, X)) =
      traceChar (-y) * stageIntegrand (cofactor i j) (fun g => f (chart i j hj y * g)) X := by
  have hT := inversionCoordinates_swap_symm_val hj (fun _ => y)
  simp only [stageIntegrand]
  rw [sum_coordinates_eq_superdiagonal, sum_coordinates_eq_superdiagonal, stageMap_symm_val,
    Units.val_mul, permutation_conj_transvection _ _ hT,
    superdiagonal_transvection_mul (cofactor_apply_j_eq hj), inversionCoordinates_symm_diag,
    mul_one, conj_complexStandardCharacter, conj_complexStandardCharacter, neg_add,
    ComplexRegularizedTate.traceChar_add, map_mul (permutation r ℂ),
    ← permutation_swap_inv_mul hj y]
  rw [show ∀ P Q T A : Langlands.GeneralLinear r ℂ,
      (P * Q)⁻¹ * (P * T * P⁻¹ * A) = Q⁻¹ * T * (P⁻¹ * A) from fun P Q T A => by group]
  ring

/-! ## The integral in stages -/

theorem continuous_traceChar : Continuous traceChar := by
  unfold traceChar
  fun_prop

theorem stageIntegrand_eq (w : Equiv.Perm (Fin r)) (f : Langlands.GeneralLinear r ℂ → ℂ)
    (x : InversionRoot w → ℂ) :
    stageIntegrand w f x =
      traceChar (-(∑ p : InversionRoot w, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0)) *
        f ((permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm x).val) := by
  rw [stageIntegrand, conj_complexStandardCharacter]

theorem norm_stageIntegrand (w : Equiv.Perm (Fin r)) (f : Langlands.GeneralLinear r ℂ → ℂ)
    (x : InversionRoot w → ℂ) :
    ‖stageIntegrand w f x‖ =
      ‖f ((permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm x).val)‖ := by
  rw [stageIntegrand_eq, norm_mul, ComplexRegularizedTate.norm_traceChar, one_mul]

theorem continuous_stageIntegrand (w : Equiv.Perm (Fin r)) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : Continuous f) : Continuous (stageIntegrand w f) := by
  have hs : Continuous fun x : InversionRoot w → ℂ =>
      ∑ p : InversionRoot w, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0 := by
    refine continuous_finsetSum _ fun p _ => ?_
    split_ifs
    · exact continuous_apply p
    · exact continuous_const
  have hg : Continuous fun x : InversionRoot w → ℂ =>
      (permutation r ℂ w)⁻¹ * ((inversionCoordinates (F := ℂ) w).symm x).val :=
    continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) w).symm.continuous)
  have h := (continuous_traceChar.comp hs.neg).mul (hf.comp hg)
  convert h using 1
  funext x
  exact stageIntegrand_eq w f x

/-- The Jacquet integral of the long element `w₀ = w₁ τ` in stages. -/
theorem integral_stage (hj : (j : ℕ) = i + 1) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : Continuous f)
    (hint : Integrable (stageIntegrand (cofactor i j * Equiv.swap i j) f)
      (kpComplexCoordinateMeasure (InversionRoot (cofactor i j * Equiv.swap i j)))) :
    ∫ x, stageIntegrand (cofactor i j * Equiv.swap i j) f x
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j * Equiv.swap i j)) =
      ∫ X, stageIntegrand (cofactor i j)
          (fun g => ∫ y, traceChar (-y) * f (chart i j hj y * g)
            ∂complexStandardMeasure.measure) X
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
  have hmp := measurePreserving_stageMap hj
  have hcont := continuous_stageIntegrand (cofactor i j * Equiv.swap i j) hf
  have hint' := (hmp.integrable_comp hcont.aestronglyMeasurable).mpr hint
  have h1 := integral_map hmp.measurable.aemeasurable
    (f := stageIntegrand (cofactor i j * Equiv.swap i j) f)
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  refine h1.trans ((integral_prod_symm _ hint').trans ?_)
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  change ∫ y, stageIntegrand _ f (stageMap hj (y, X)) ∂complexStandardMeasure.measure = _
  simp only [stageIntegrand_stageMap hj]
  simp only [stageIntegrand]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- The `L¹` norm of the Jacquet integrand of `w₀ = w₁ τ` in stages. -/
theorem lintegral_stage (hj : (j : ℕ) = i + 1) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : Continuous f) :
    ∫⁻ x, ‖stageIntegrand (cofactor i j * Equiv.swap i j) f x‖ₑ
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j * Equiv.swap i j)) =
      ∫⁻ X, ∫⁻ y, ‖f (chart i j hj y * ((permutation r ℂ (cofactor i j))⁻¹ *
          ((inversionCoordinates (F := ℂ) (cofactor i j)).symm X).val))‖ₑ
            ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
  have hmp := measurePreserving_stageMap hj
  have hcont := continuous_stageIntegrand (cofactor i j * Equiv.swap i j) hf
  refine (hmp.lintegral_comp (f := fun x => ‖stageIntegrand _ f x‖ₑ)
    hcont.enorm.measurable).symm.trans ((lintegral_prod_symm _
      (hcont.enorm.measurable.comp hmp.measurable).aemeasurable).trans ?_)
  refine lintegral_congr fun X => lintegral_congr fun y => ?_
  change ‖stageIntegrand _ f (stageMap hj (y, X))‖ₑ = _
  rw [stageIntegrand_stageMap hj, ← ofReal_norm, ← ofReal_norm, norm_mul,
    ComplexRegularizedTate.norm_traceChar, one_mul, norm_stageIntegrand]

theorem kpComplexCoordinateJacquetIntegral_eq_stages (hj : (j : ℕ) = i + 1)
    {f : Langlands.GeneralLinear r ℂ → ℂ} (hf : Continuous f)
    (hint : Integrable (kpComplexCoordinateJacquetIntegrand f)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) :
    kpComplexCoordinateJacquetIntegral f =
      ∫ X, stageIntegrand (cofactor i j)
          (fun g => ∫ y, traceChar (-y) * f (chart i j hj y * g)
            ∂complexStandardMeasure.measure) X
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
  have key : ∀ w : Equiv.Perm (Fin r), w = cofactor i j * Equiv.swap i j →
      Integrable (stageIntegrand w f) (kpComplexCoordinateMeasure (InversionRoot w)) →
      ∫ x, stageIntegrand w f x ∂kpComplexCoordinateMeasure (InversionRoot w) =
        ∫ X, stageIntegrand (cofactor i j)
          (fun g => ∫ y, traceChar (-y) * f (chart i j hj y * g)
            ∂complexStandardMeasure.measure) X
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
    rintro w rfl h
    exact integral_stage hj hf h
  exact key Fin.revPerm (cofactor_mul_swap i j).symm hint

theorem lintegral_kpComplexCoordinateJacquetIntegrand_eq_stages (hj : (j : ℕ) = i + 1)
    {f : Langlands.GeneralLinear r ℂ → ℂ} (hf : Continuous f) :
    ∫⁻ x, ‖kpComplexCoordinateJacquetIntegrand f x‖ₑ
        ∂kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))) =
      ∫⁻ X, ∫⁻ y, ‖f (chart i j hj y * ((permutation r ℂ (cofactor i j))⁻¹ *
          ((inversionCoordinates (F := ℂ) (cofactor i j)).symm X).val))‖ₑ
            ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
  have key : ∀ w : Equiv.Perm (Fin r), w = cofactor i j * Equiv.swap i j →
      ∫⁻ x, ‖stageIntegrand w f x‖ₑ ∂kpComplexCoordinateMeasure (InversionRoot w) =
      ∫⁻ X, ∫⁻ y, ‖f (chart i j hj y * ((permutation r ℂ (cofactor i j))⁻¹ *
          ((inversionCoordinates (F := ℂ) (cofactor i j)).symm X).val))‖ₑ
            ∂complexStandardMeasure.measure
        ∂kpComplexCoordinateMeasure (InversionRoot (cofactor i j)) := by
    rintro w rfl
    exact lintegral_stage hj hf
  exact key Fin.revPerm (cofactor_mul_swap i j).symm

end Langlands.KazhdanPatterson.SimpleStages
