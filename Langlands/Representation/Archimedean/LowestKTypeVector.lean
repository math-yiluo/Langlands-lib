import Langlands.Representation.Archimedean.LowestKTypeHolomorphic
import Langlands.Representation.Archimedean.ComplexJacquetBorel
import Langlands.Representation.Archimedean.ComplexLanglandsLowestKTypeStatement

/-!
# The lowest `U(n)`-type vector of a sorted complex principal series

For characters `d_0, …, d_{n-1}` whose weights are the minor weights
`minorWeight c e i = e + ∑_{j : n - (j + 1) ≤ i} c_j` (non-decreasing in `i`), the
`U(n)`-finite functions of the standard module contain a vector whose restriction to `U(n)` is
the minor monomial `κ ↦ det(κ)^e ∏_j Δ_{j+1}(κ)^{c_j}`.
-/

noncomputable section

open Matrix Finset
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open ComplexLowestKType ComplexMinorProduct ComplexPrincipalSeriesExtension ComplexGramFormula
open Langlands.LocalFactor.Archimedean

variable {n : ℕ}

/-- The `U(n)`-finite functions of the standard module of `ds`. -/
abbrev SF (n : ℕ) (ds : List ComplexCharacterData) :
    Submodule ℂ (Langlands.GeneralLinear n ℂ → ℂ) :=
  kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)

/-- The principal-series character of `List.ofFn d` on diagonal phases. -/
theorem principalSeriesCharacter_ofFn_phase (d : Fin n → ComplexCharacterData)
    (a : Fin n → ℂˣ) :
    principalSeriesCharacter ℂ n (complexPositionCharacter (List.ofFn d))
        (fun i => phaseUnit (a i)) =
      ∏ i, ((phaseUnit (a i) : ℂˣ) : ℂ) ^ (d i).weight := by
  rw [principalSeriesCharacter_ofFn]
  exact Finset.prod_congr rfl fun i _ => borelFactor_of_norm_eq_one _ _ (norm_phaseUnit _)

theorem continuous_minorMonomial_unitary (c : Fin n → ℕ) (e : ℤ) :
    Continuous fun κ : Matrix.unitaryGroup (Fin n) ℂ =>
      minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ) := by
  have hcont : ContinuousOn (minorMonomial c e) {y : Matrix (Fin n) (Fin n) ℂ | IsUnit y} :=
    (contDiffOn_minorMonomial c e).continuousOn
  refine hcont.comp_continuous continuous_subtype_val fun κ => ?_
  exact (Unitary.toUnits κ).isUnit

/-- The right translates of the minor monomial on `U(n)` span a finite-dimensional space. -/
theorem finiteDimensional_minorMonomial_unitary (c : Fin n → ℕ) (e : ℤ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ =>
      fun x : Matrix.unitaryGroup (Fin n) ℂ =>
        minorMonomial c e ((x * k : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))) := by
  have hfin := minorFun_mem_kFiniteVectors (n := n) c e
  rw [mem_kFiniteVectors_iff] at hfin
  let res : (Langlands.GeneralLinear n ℂ → ℂ) →ₗ[ℂ] (Matrix.unitaryGroup (Fin n) ℂ → ℂ) :=
    { toFun := fun F x => F (Unitary.toUnits x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k :
    unitaryCompact ℂ n => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ)
      (k : Langlands.GeneralLinear n ℂ) (minorFun c e))).map res) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨⟨Unitary.toUnits k, k.2⟩, rfl⟩, ?_⟩
  funext x
  rfl

/-- **The sorted lowest `U(n)`-type vector.** -/
theorem exists_minorMonomial_vector (d : Fin n → ComplexCharacterData) (c : Fin n → ℕ) (e : ℤ)
    (hw : ∀ i, (d i).weight = minorWeight c e i) :
    ∃ f : SF n (List.ofFn d), ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨f, hf, hfκ⟩ := complexPrincipalSeriesExtension n (List.ofFn d)
    (fun κ => minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ))
    (continuous_minorMonomial_unitary c e) (finiteDimensional_minorMonomial_unitary c e)
    (fun a κ => by
      rw [principalSeriesCharacter_ofFn_phase]
      show minorMonomial c e ((phaseMatrix a : Matrix (Fin n) (Fin n) ℂ) * κ) = _
      rw [phaseMatrix_val, minorMonomial_upper_mul c e (blockTriangular_diagonal _)
        (fun i => by simp)]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [diagonal_apply_eq, hw i])
  exact ⟨⟨f, hf⟩, hfκ⟩

/-! ## The complexified compact action -/

/-- The skew-Hermitian part `(Z - Zᴴ)/2` of `Z`. -/
abbrev skewPart (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • (Z - Zᴴ)

/-- The skew-Hermitian matrix `(Z + Zᴴ)/(2i)`, so that `Z = skewPart Z + i • imPart Z`. -/
abbrev imPart (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * Complex.I)⁻¹ • (Z + Zᴴ)

theorem star_skewPart (Z : Matrix (Fin n) (Fin n) ℂ) : star (skewPart Z) = -skewPart Z := by
  change (skewPart Z)ᴴ = _
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
  simp

theorem star_imPart (Z : Matrix (Fin n) (Fin n) ℂ) : star (imPart Z) = -imPart Z := by
  change (imPart Z)ᴴ = _
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by simp
  rw [this, neg_smul]

theorem skewPart_add_I_smul_imPart (Z : Matrix (Fin n) (Fin n) ℂ) :
    skewPart Z + Complex.I • imPart Z = Z := by
  rw [smul_smul]
  have : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
  rw [this, ← smul_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem complexCompactAction_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Z : Matrix (Fin n) (Fin n) ℂ) (v : V) :
    complexCompactAction π Z v =
      π ((1 : ℂ) ⊗ₜ[ℝ] skewPart Z) v + Complex.I • π ((1 : ℂ) ⊗ₜ[ℝ] imPart Z) v := by
  have h : Complex.I ⊗ₜ[ℝ] imPart Z = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imPart Z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  unfold complexCompactAction
  rw [h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

theorem rightDerivative_add_dir' (X Y : Matrix (Fin n) (Fin n) ℂ)
    (f : Langlands.GeneralLinear n ℂ → ℂ) (g : Langlands.GeneralLinear n ℂ) :
    rightDerivative (matrixModel ℂ n) (X + Y) f g =
      rightDerivative (matrixModel ℂ n) X f g + rightDerivative (matrixModel ℂ n) Y f g := by
  unfold rightDerivative
  exact map_add _ X Y

/-- Evaluation at a unitary matrix, as a linear functional. -/
def evalAt (ds : List ComplexCharacterData) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    SF n ds →ₗ[ℂ] ℂ where
  toFun f := (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Along a skew-Hermitian direction, the right derivative of a vector restricting to the minor
monomial on `U(n)` is the right derivative of the minor monomial. -/
theorem lie_apply_of_minorMonomial (ds : List ComplexCharacterData) (c : Fin n → ℕ) (e : ℤ)
    (f : SF n ds) (hf : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ))
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : star Y = -Y) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    ((complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] Y) f : SF n ds) : Langlands.GeneralLinear n ℂ → ℂ)
        (Unitary.toUnits κ) =
      rightDerivative (matrixModel ℂ n) Y (minorFun c e) (Unitary.toUnits κ) := by
  have h1 := hasDerivAt_skewExp (isComplexGKModule_complexStandardModule n ds) hY
    (evalAt ds κ) f 0
  have hk0 : skewExp ((0 : ℝ) • Y) (star_real_smul_of_skew hY 0) = 1 := skewExp_zero_smul hY
  rw [hk0, map_one, Module.End.one_apply] at h1
  -- the function along the curve is the minor monomial of `κ exp(tY)`
  have hfun : (fun t : ℝ => evalAt ds κ (complexStandardRep n ds
      (skewExp (t • Y) (star_real_smul_of_skew hY t)) f)) =
      fun t : ℝ => minorMonomial c e ((κ : Matrix (Fin n) (Fin n) ℂ) * NormedSpace.exp (t • Y)) := by
    funext t
    change (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ *
      Unitary.toUnits (skewExp (t • Y) (star_real_smul_of_skew hY t))) = _
    rw [← map_mul, hf]
    rfl
  rw [hfun] at h1
  -- the same derivative by the chain rule
  have hcurve : HasDerivAt (fun t : ℝ => (κ : Matrix (Fin n) (Fin n) ℂ) * NormedSpace.exp (t • Y))
      ((κ : Matrix (Fin n) (Fin n) ℂ) * Y) 0 := by
    have := (hasDerivAt_exp_smul_zero Y).const_mul (κ : Matrix (Fin n) (Fin n) ℂ)
    simpa using this
  have hκ : IsUnit (κ : Matrix (Fin n) (Fin n) ℂ) := (Unitary.toUnits κ).isUnit
  have hdiff : DifferentiableAt ℝ (minorMonomial c e) (κ : Matrix (Fin n) (Fin n) ℂ) :=
    (differentiableAt_minorMonomial c e hκ).restrictScalars ℝ
  have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have heq := h1.unique h2
  change evalAt ds κ (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] Y) f) = _
  rw [heq, rightDerivative_eq_fderiv (contMDiff_minorFun c e),
    (unitsExtension_minorFun_eventuallyEq c e (Unitary.toUnits κ)).fderiv_eq]
  rfl

/-- **The complexified compact action on the sorted lowest `U(n)`-type vector.** On `U(n)`, the
action of `Z` is the right derivative of the minor monomial along `Z`. -/
theorem complexCompactAction_apply_of_minorMonomial (ds : List ComplexCharacterData)
    (c : Fin n → ℕ) (e : ℤ) (f : SF n ds) (hf : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ))
    (Z : Matrix (Fin n) (Fin n) ℂ) (κ : Matrix.unitaryGroup (Fin n) ℂ) :
    ((complexCompactAction (complexStandardLie n ds) Z f : SF n ds) :
        Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
      rightDerivative (matrixModel ℂ n) Z (minorFun c e) (Unitary.toUnits κ) := by
  rw [complexCompactAction_apply, Submodule.coe_add, Pi.add_apply, Submodule.coe_smul,
    Pi.smul_apply, lie_apply_of_minorMonomial ds c e f hf (star_skewPart Z),
    lie_apply_of_minorMonomial ds c e f hf (star_imPart Z), smul_eq_mul,
    ← rightDerivative_minorFun_I_smul, ← rightDerivative_add_dir', skewPart_add_I_smul_imPart]

/-! ## The highest weight -/

/-- The right weight `e + ∑_{j ≥ p} c_j` of the minor monomial at the column `p`. -/
def rightWt (c : Fin n → ℕ) (e : ℤ) (p : Fin n) : ℤ :=
  e + ∑ j ∈ univ.filter (fun j : Fin n => p ≤ j), (c j : ℤ)

theorem rightCharDeriv_single_ne (c : Fin n → ℕ) (e : ℤ) {p q : Fin n} (h : p ≠ q) :
    rightCharDeriv c e (single p q (1 : ℂ)) = 0 := by
  unfold rightCharDeriv
  have hconst : (fun t : ℝ => rightChar c e (1 + t • single p q (1 : ℂ))) = fun _ => 1 := by
    funext t
    have hM : (1 : Matrix (Fin n) (Fin n) ℂ) + t • single p q (1 : ℂ) =
        Matrix.transvection p q (t : ℂ) := by
      rw [Matrix.transvection, smul_single]
      congr 2
      simp
    have hdiag : ∀ a : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) + t • single p q (1 : ℂ)) a a = 1 := by
      intro a
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, single_apply]
      have : ¬ (p = a ∧ q = a) := fun h' => h (h'.1.trans h'.2.symm)
      simp [this]
    have hdet : (Matrix.transvection p q (t : ℂ)).det = 1 := by simp [h]
    unfold rightChar
    rw [hM, hdet, _root_.one_zpow, one_mul]
    refine Finset.prod_eq_one fun j _ => ?_
    have : ∀ t', (Matrix.transvection p q (t : ℂ)) (topIdx j t') (topIdx j t') = 1 := by
      intro t'
      rw [← hM]
      exact hdiag _
    simp [this]
  rw [hconst, deriv_const]

theorem rightChar_one_add_single_self (c : Fin n → ℕ) (e : ℤ) (p : Fin n) (t : ℝ)
    (ht : (1 : ℂ) + t ≠ 0) :
    rightChar c e (1 + t • single p p (1 : ℂ)) = (1 + (t : ℂ)) ^ rightWt c e p := by
  have hM : (1 : Matrix (Fin n) (Fin n) ℂ) + t • single p p (1 : ℂ) =
      Matrix.diagonal fun a => if a = p then 1 + (t : ℂ) else 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hap : a = p
      · subst hap; simp
      · simp [hap, Ne.symm hap]
    · simp [hab, single_apply, Matrix.one_apply_ne hab]
      intro hpa hpb
      exact absurd (hpa.symm.trans hpb) hab
  unfold rightChar
  rw [hM, Matrix.det_diagonal]
  simp only [Matrix.diagonal_apply_eq]
  have hdet : (∏ a : Fin n, if a = p then 1 + (t : ℂ) else 1) = 1 + (t : ℂ) := by
    rw [Finset.prod_ite_eq' Finset.univ p]
    simp
  have hj : ∀ j : Fin n, (∏ t' : Fin (j + 1), if topIdx j t' = p then 1 + (t : ℂ) else 1) =
      if p ≤ j then 1 + (t : ℂ) else 1 := by
    intro j
    by_cases hpj : p ≤ j
    · simp only [hpj, ite_true]
      have hp : (p : ℕ) < j + 1 := by have := Fin.le_def.mp hpj; omega
      rw [Finset.prod_eq_single ⟨p, hp⟩]
      · simp [topIdx]
      · intro b _ hb
        have : topIdx j b ≠ p := by
          intro h'
          apply hb
          ext
          have := congrArg Fin.val h'
          simpa [topIdx] using this
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [hpj, ite_false]
      refine Finset.prod_eq_one fun b _ => ?_
      have : topIdx j b ≠ p := by
        intro h'
        apply hpj
        rw [← h']
        simp only [topIdx, Fin.le_def]
        have := b.isLt
        omega
      simp [this]
  rw [hdet]
  simp only [hj, ite_pow, one_pow]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum, rightWt,
    zpow_add₀ ht, ← zpow_natCast]
  push_cast
  rfl

theorem rightCharDeriv_single_self (c : Fin n → ℕ) (e : ℤ) (p : Fin n) :
    rightCharDeriv c e (single p p (1 : ℂ)) = (rightWt c e p : ℂ) := by
  unfold rightCharDeriv
  have hev : (fun t : ℝ => rightChar c e (1 + t • single p p (1 : ℂ))) =ᶠ[nhds 0]
      fun t : ℝ => (1 + (t : ℂ)) ^ rightWt c e p := by
    have hcont : Continuous fun t : ℝ => (1 : ℂ) + t := continuous_const.add Complex.continuous_ofReal
    have hopen : IsOpen {t : ℝ | (1 : ℂ) + t ≠ 0} := isOpen_ne_fun hcont continuous_const
    filter_upwards [hopen.mem_nhds (by simp)] with t ht
    exact rightChar_one_add_single_self c e p t ht
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ => (1 : ℂ) + t) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (1 : ℂ)
  have := (hasDerivAt_zpow (rightWt c e p) ((1 : ℂ) + ((0 : ℝ) : ℂ)) (Or.inl (by simp))).comp
    (0 : ℝ) hd
  rw [show (fun t : ℝ => (1 + (t : ℂ)) ^ rightWt c e p) =
    (fun x : ℂ => x ^ rightWt c e p) ∘ (fun t : ℝ => (1 : ℂ) + t) from rfl, this.deriv]
  simp

/-- Two `U(n)`-finite functions of a standard module that agree on `U(n)` are equal. -/
theorem SF.ext_unitary {ds : List ComplexCharacterData} {x y : SF n ds}
    (h : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (x : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        (y : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ)) : x = y := by
  refine Subtype.ext (eq_of_eqOn_unitary (Submodule.mem_inf.mp x.2).1
    (Submodule.mem_inf.mp y.2).1 fun k hk => ?_)
  rw [← toUnits_coe_mem hk]
  exact h _

/-- Along an upper triangular `Z`, the complexified compact action multiplies the sorted vector
by the infinitesimal right character. -/
theorem complexCompactAction_minorVector_of_upper (ds : List ComplexCharacterData)
    (c : Fin n → ℕ) (e : ℤ) (f : SF n ds) (hf : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.IsUpperTriangular) :
    complexCompactAction (complexStandardLie n ds) Z f = rightCharDeriv c e Z • f := by
  refine SF.ext_unitary fun κ => ?_
  rw [complexCompactAction_apply_of_minorMonomial ds c e f hf Z κ,
    rightDerivative_minorFun hZ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf]
  rfl

theorem single_isUpperTriangular {p q : Fin n} (h : p ≤ q) :
    (single p q (1 : ℂ)).IsUpperTriangular := by
  intro a b hab
  rw [single_apply]
  have : ¬ (p = a ∧ q = b) := by
    rintro ⟨rfl, rfl⟩
    exact absurd h (not_le.mpr hab)
  simp [this]

theorem minorVector_ne_zero (ds : List ComplexCharacterData) (c : Fin n → ℕ) (e : ℤ)
    (f : SF n ds) (hf : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ)) : f ≠ 0 := by
  intro h0
  have := hf (revUnitary n)
  rw [h0] at this
  exact minorMonomial_revUnitary_ne_zero c e this.symm

/-- **The sorted vector is a highest weight vector** of weight `p ↦ e + ∑_{j ≥ p} c_j` for the
complexified compact action. -/
theorem isHighestWeightVector_minorVector (ds : List ComplexCharacterData) (c : Fin n → ℕ)
    (e : ℤ) (f : SF n ds) (hf : ∀ κ : Matrix.unitaryGroup (Fin n) ℂ,
      (f : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits κ) =
        minorMonomial c e (κ : Matrix (Fin n) (Fin n) ℂ)) :
    GLPRV.IsHighestWeightVector (complexCompactAction (complexStandardLie n ds))
      (fun p => ((rightWt c e p : ℤ) : ℂ)) f := by
  refine ⟨minorVector_ne_zero ds c e f hf, fun p q hpq => ?_, fun p => ?_⟩
  · rw [complexCompactAction_minorVector_of_upper ds c e f hf (single_isUpperTriangular hpq.le),
      rightCharDeriv_single_ne c e (ne_of_lt hpq), zero_smul]
  · rw [complexCompactAction_minorVector_of_upper ds c e f hf (single_isUpperTriangular le_rfl),
      rightCharDeriv_single_self]

end Langlands.Archimedean.LowestKType
