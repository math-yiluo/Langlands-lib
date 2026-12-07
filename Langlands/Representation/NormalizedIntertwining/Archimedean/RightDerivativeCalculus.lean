import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule

/-!
# Iterated right derivatives of right translates

For `F = ℝ` or `ℂ` and a smooth function `f` on `GL_N(F)`, the iterated right derivative of the
right translate `R(h) f` along a word `D` is the right translate of the iterated derivative of
`f` along the conjugated word `h⁻¹ D h`. Expanding the conjugated letters in a fixed real basis of
`M_N(F)` shows that `(k, h) ↦ (R(D) R(h) f)(k)` is jointly continuous, and gives bounds
polynomial in `‖h‖ ‖h⁻¹‖` for functions of a space stable under right derivatives. Over the
compact block Levi `K_M` this yields the continuous majorant
`h ↦ sup_{k ∈ K_M} |(R(D) R(h) f)(k)|`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] {N : ℕ}

variable (F N) in
/-- A fixed real basis of `M_N(F)`. -/
abbrev matrixBasis :
    Module.Basis (Fin (Module.finrank ℝ (Matrix (Fin N) (Fin N) F))) ℝ
      (Matrix (Fin N) (Fin N) F) :=
  Module.finBasis ℝ (Matrix (Fin N) (Fin N) F)

/-- The conjugated direction `h⁻¹ X h`. -/
abbrev adjointInv (h : Langlands.GeneralLinear N F) (X : Matrix (Fin N) (Fin N) F) :
    Matrix (Fin N) (Fin N) F :=
  ((h⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X *
    (h : Matrix (Fin N) (Fin N) F)

/-- The right derivative along `X` expanded in the basis `matrixBasis F N`. -/
theorem rightDerivative_eq_sum_basis (X : Matrix (Fin N) (Fin N) F)
    (f : Langlands.GeneralLinear N F → ℂ) :
    rightDerivative (matrixModel F N) X f =
      ∑ e, (((matrixBasis F N).repr X e : ℝ) : ℂ) •
        rightDerivative (matrixModel F N) (matrixBasis F N e) f := by
  conv_lhs => rw [← (matrixBasis F N).sum_repr X]
  rw [rightDerivative_sum_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  funext g
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Iterated right derivatives of finite linear combinations of smooth functions. -/
theorem iteratedRightDerivative_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {f : ι → Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (f i))
    (Xs : List (Matrix (Fin N) (Fin N) F)) :
    iteratedRightDerivative F Xs (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i • iteratedRightDerivative F Xs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := iteratedRightDerivative_smul
      (contMDiff_const (c := (0 : ℂ)) (I := matrixModel F N)) 0 Xs
    simpa using h0
  | insert a s has ih =>
    have hsum : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (∑ i ∈ s, c i • f i) := by
      have : (∑ i ∈ s, c i • f i) = fun g => ∑ i ∈ s, (c i • f i) g := by
        funext g
        simp only [Finset.sum_apply]
      rw [this]
      exact contMDiff_finsetSum fun i _ =>
        ((c i • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp (hf i)
    have hca : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (c a • f a) :=
      ((c a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp (hf a)
    rw [Finset.sum_insert has, Finset.sum_insert has, iteratedRightDerivative_add hca hsum,
      iteratedRightDerivative_smul (hf a), ih]

/-- Expanding the last letter of a word in the basis `matrixBasis F N`. -/
theorem iteratedRightDerivative_append_singleton {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (D : List (Matrix (Fin N) (Fin N) F))
    (X : Matrix (Fin N) (Fin N) F) :
    iteratedRightDerivative F (D ++ [X]) f =
      ∑ e, (((matrixBasis F N).repr X e : ℝ) : ℂ) •
        iteratedRightDerivative F D (rightDerivative (matrixModel F N) (matrixBasis F N e) f) := by
  rw [iteratedRightDerivative_append]
  change iteratedRightDerivative F D (rightDerivative (matrixModel F N) X f) = _
  rw [rightDerivative_eq_sum_basis, iteratedRightDerivative_finset_sum _ _
    (fun e => contMDiff_rightDerivative hf _)]

/-- The coordinates of the conjugated direction depend continuously on `h`. -/
theorem continuous_repr_adjointInv (X : Matrix (Fin N) (Fin N) F)
    (e : Fin (Module.finrank ℝ (Matrix (Fin N) (Fin N) F))) :
    Continuous fun h : Langlands.GeneralLinear N F => (matrixBasis F N).repr (adjointInv h X) e := by
  have hc : Continuous ((matrixBasis F N).coord e) :=
    LinearMap.continuous_of_finiteDimensional _
  have hconj : Continuous fun h : Langlands.GeneralLinear N F => adjointInv h X :=
    ((Units.continuous_val.comp continuous_inv).mul continuous_const).mul Units.continuous_val
  exact hc.comp hconj

/-- Joint continuity of `(z, h) ↦ (R(h⁻¹ D h) f)(z)`. -/
theorem continuous_iteratedRightDerivative_adjointInv (D : List (Matrix (Fin N) (Fin N) F)) :
    ∀ {f : Langlands.GeneralLinear N F → ℂ}, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
      Continuous fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
        iteratedRightDerivative F (D.map (adjointInv p.2)) f p.1 := by
  induction D using List.reverseRecOn with
  | nil =>
    intro f hf
    exact hf.continuous.comp continuous_fst
  | append_singleton D X ih =>
    intro f hf
    have h1 : (fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
        iteratedRightDerivative F ((D ++ [X]).map (adjointInv p.2)) f p.1) =
        fun p => ∑ e, (((matrixBasis F N).repr (adjointInv p.2 X) e : ℝ) : ℂ) *
          iteratedRightDerivative F (D.map (adjointInv p.2))
            (rightDerivative (matrixModel F N) (matrixBasis F N e) f) p.1 := by
      funext p
      rw [List.map_append, List.map_singleton, iteratedRightDerivative_append_singleton hf]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    refine continuous_finsetSum _ fun e _ => ?_
    exact (Complex.continuous_ofReal.comp
      ((continuous_repr_adjointInv X e).comp continuous_snd)).mul
      (ih (contMDiff_rightDerivative hf _))

/-- Joint continuity of `(h, k) ↦ (R(D) R(h) f)(k)`. -/
theorem continuous_iteratedRightDerivative_rightTranslation
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (D : List (Matrix (Fin N) (Fin N) F)) :
    Continuous fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
      iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) p.1 f) p.2 := by
  have h1 : (fun p : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
      iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) p.1 f) p.2) =
      (fun q : Langlands.GeneralLinear N F × Langlands.GeneralLinear N F =>
        iteratedRightDerivative F (D.map (adjointInv q.2)) f q.1) ∘
        fun p => (p.2 * p.1, p.1) := by
    funext p
    rw [iteratedRightDerivative_rightTranslation hf]
    rfl
  rw [h1]
  exact (continuous_iteratedRightDerivative_adjointInv D hf).comp
    ((continuous_snd.mul continuous_fst).prodMk continuous_fst)

/-- For a space of smooth functions stable under right derivatives whose members are bounded by
multiples of a weight `w`, the derivatives along conjugated words are bounded by multiples of
`(‖h‖ ‖h⁻¹‖)^{|D|} w`. -/
theorem exists_bound_iteratedRightDerivative_adjointInv
    {S : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)}
    (hsm : ∀ f ∈ S, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hder : ∀ f ∈ S, ∀ X, rightDerivative (matrixModel F N) X f ∈ S)
    {w : Langlands.GeneralLinear N F → ℝ} (hw0 : ∀ z, 0 ≤ w z)
    (hw : ∀ f ∈ S, ∃ C, ∀ z, ‖f z‖ ≤ C * w z) (D : List (Matrix (Fin N) (Fin N) F)) :
    ∀ f ∈ S, ∃ C, 0 ≤ C ∧ ∀ h z,
      ‖iteratedRightDerivative F (D.map (adjointInv h)) f z‖ ≤
        C * (‖(h : Matrix (Fin N) (Fin N) F)‖ *
          ‖((h⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)‖) ^ D.length * w z := by
  induction D using List.reverseRecOn with
  | nil =>
    intro f hf
    obtain ⟨C, hC⟩ := hw f hf
    refine ⟨max C 0, le_max_right _ _, fun h z => ?_⟩
    simp only [List.map_nil, List.length_nil, pow_zero, mul_one]
    exact (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 z))
  | append_singleton D X ih =>
    intro f hf
    choose C hC0 hC using fun e => ih _ (hder f hf (matrixBasis F N e))
    set K : Fin (Module.finrank ℝ (Matrix (Fin N) (Fin N) F)) → ℝ := fun e =>
      ‖((matrixBasis F N).coord e).toContinuousLinearMap‖ * ‖X‖ with hK
    refine ⟨∑ e, K e * C e,
      Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (hC0 e), fun h z => ?_⟩
    set A := ‖(h : Matrix (Fin N) (Fin N) F)‖ *
      ‖((h⁻¹ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)‖ with hA
    have hA0 : 0 ≤ A := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hcoord : ∀ e, ‖(((matrixBasis F N).repr (adjointInv h X) e : ℝ) : ℂ)‖ ≤ K e * A := by
      intro e
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(matrixBasis F N).repr (adjointInv h X) e| ≤
          ‖((matrixBasis F N).coord e).toContinuousLinearMap‖ * ‖adjointInv h X‖ := by
        have := ((matrixBasis F N).coord e).toContinuousLinearMap.le_opNorm (adjointInv h X)
        simpa [Module.Basis.coord_apply, Real.norm_eq_abs] using this
      have h2 : ‖adjointInv h X‖ ≤ A * ‖X‖ := by
        calc ‖adjointInv h X‖ ≤ ‖((h⁻¹ : Langlands.GeneralLinear N F) :
              Matrix (Fin N) (Fin N) F)‖ * ‖X‖ * ‖(h : Matrix (Fin N) (Fin N) F)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ = A * ‖X‖ := by rw [hA]; ring
      calc |(matrixBasis F N).repr (adjointInv h X) e| ≤
            ‖((matrixBasis F N).coord e).toContinuousLinearMap‖ * (A * ‖X‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = K e * A := by rw [hK]; ring
    rw [List.map_append, List.map_singleton, iteratedRightDerivative_append_singleton (hsm f hf)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.length_append,
      List.length_singleton, pow_succ]
    calc ‖∑ e, (((matrixBasis F N).repr (adjointInv h X) e : ℝ) : ℂ) *
          iteratedRightDerivative F (D.map (adjointInv h))
            (rightDerivative (matrixModel F N) (matrixBasis F N e) f) z‖
        ≤ ∑ e, ‖(((matrixBasis F N).repr (adjointInv h X) e : ℝ) : ℂ)‖ *
          ‖iteratedRightDerivative F (D.map (adjointInv h))
            (rightDerivative (matrixModel F N) (matrixBasis F N e) f) z‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => norm_mul _ _))
      _ ≤ ∑ e, (K e * A) * (C e * A ^ D.length * w z) :=
          Finset.sum_le_sum fun e _ => mul_le_mul (hcoord e) (hC e h z) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA0)
      _ = (∑ e, K e * C e) * (A ^ D.length * A) * w z := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring

/-! ### The supremum over the compact block Levi -/

/-- The compact block Levi is compact. -/
theorem isCompact_compactLevi (B : BlockShape N) : IsCompact (compactLevi F B) := by
  have hK : IsCompact (Set.univ.pi fun i : Fin B.length =>
      (unitaryCompact F (B.size i) : Set (Langlands.GeneralLinear (B.size i) F))) :=
    isCompact_univ_pi fun i => isCompact_unitaryCompact_set F (B.size i)
  have h := hK.image (B.leviEmbeddingContinuous F).continuous
  convert h using 1
  ext g
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨fun i => (k i : Langlands.GeneralLinear (B.size i) F),
      fun i _ => (k i).2, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fun i => ⟨m i, hm i (Set.mem_univ i)⟩, rfl⟩

theorem one_mem_compactLevi (B : BlockShape N) :
    (1 : Langlands.GeneralLinear N F) ∈ compactLevi F B :=
  ⟨fun _ => 1, map_one _⟩

variable (F) in
/-- The majorant `h ↦ sup_{k ∈ K_M} |(R(D) R(h) f)(k)|`. -/
def leviSupMajorant (B : BlockShape N) (D : List (Matrix (Fin N) (Fin N) F))
    (f : Langlands.GeneralLinear N F → ℂ) (h : Langlands.GeneralLinear N F) : ℝ :=
  sSup ((fun k => ‖iteratedRightDerivative F D
    (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) h f) k‖) '' compactLevi F B)

theorem continuous_leviSupMajorant (B : BlockShape N) (D : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    Continuous (leviSupMajorant F B D f) :=
  (isCompact_compactLevi B).continuous_sSup
    (continuous_iteratedRightDerivative_rightTranslation hf D).norm

theorem norm_le_leviSupMajorant (B : BlockShape N) (D : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (h : Langlands.GeneralLinear N F) {k : Langlands.GeneralLinear N F}
    (hk : k ∈ compactLevi F B) :
    ‖iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) h f) k‖ ≤
      leviSupMajorant F B D f h := by
  refine le_csSup ?_ ⟨k, hk, rfl⟩
  exact ((isCompact_compactLevi B).image
    ((continuous_iteratedRightDerivative_rightTranslation hf D).norm.comp
      (continuous_const.prodMk continuous_id))).bddAbove

/-- The majorant is bounded by any bound valid on `K_M`. -/
theorem leviSupMajorant_le (B : BlockShape N) (D : List (Matrix (Fin N) (Fin N) F))
    (f : Langlands.GeneralLinear N F → ℂ) (h : Langlands.GeneralLinear N F) {M : ℝ}
    (hM : ∀ k ∈ compactLevi F B, ‖iteratedRightDerivative F D
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) h f) k‖ ≤ M) :
    leviSupMajorant F B D f h ≤ M :=
  csSup_le ⟨_, 1, one_mem_compactLevi B, rfl⟩ (by
    rintro _ ⟨k, hk, rfl⟩
    exact hM k hk)

theorem leviSupMajorant_nonneg (B : BlockShape N) (D : List (Matrix (Fin N) (Fin N) F))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (h : Langlands.GeneralLinear N F) : 0 ≤ leviSupMajorant F B D f h :=
  (norm_nonneg _).trans (norm_le_leviSupMajorant B D hf h (one_mem_compactLevi B))

end Langlands.NormalizedIntertwining.Archimedean
