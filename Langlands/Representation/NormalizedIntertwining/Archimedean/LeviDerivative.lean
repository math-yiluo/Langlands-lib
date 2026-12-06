import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Representation.Archimedean.TransposePairingRestriction
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Right derivatives along curves and on the block Levi

For `F = ℝ` or `ℂ` (any `RCLike F`) this file computes right derivatives `R(Y) f` of smooth
functions on `GL_n(F)` as derivatives along curves `t ↦ g γ(t)` with `γ(0) = 1` and
`γ'(0) = Y`, in particular along `t ↦ exp(t Y)`. For a block shape of `N` it splits a direction
`Y ∈ 𝔤𝔩_N(F)` as `Y = (Y - Y_𝔨) + Y_𝔨` with `Y_𝔨` skew-Hermitian and `Y - Y_𝔨` block upper
triangular with the same diagonal blocks as `Y`, and it differentiates sums of products of
smooth functions on the block Levi along curves. It also proves the Leibniz rule, the
derivative of a multiplicative function, and the derivative of `t ↦ Λ(R(exp tY) h)` for a
function `h` whose translates lie in a finite-dimensional space. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F]

/-! ### Derivatives along curves -/

section Curves

variable {n : ℕ}

/-- `R(Y) f (g)` is the derivative at `0` of `t ↦ f̃(g γ(t))` for a curve `γ` of matrices with
`γ(0) = 1` and `γ'(0) = Y`, where `f̃` extends `f` by `0` off the units. -/
theorem hasDerivAt_unitsExtension_mul_curve {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear n F)
    {γ : ℝ → Matrix (Fin n) (Fin n) F} {Y : Matrix (Fin n) (Fin n) F}
    (hγ : HasDerivAt γ Y 0) (hγ0 : γ 0 = 1) :
    HasDerivAt (fun t => unitsExtension f ((g : Matrix (Fin n) (Fin n) F) * γ t))
      (rightDerivative (matrixModel F n) Y f g) 0 := by
  rw [rightDerivative_eq_fderiv hf Y g]
  have h1 : HasFDerivAt (unitsExtension f)
      (fderiv ℝ (unitsExtension f) (g : Matrix (Fin n) (Fin n) F))
      ((g : Matrix (Fin n) (Fin n) F) * γ 0) := by
    rw [hγ0, mul_one]
    exact (differentiableAt_unitsExtension hf (Units.isUnit g)).hasFDerivAt
  exact h1.comp_hasDerivAt (0 : ℝ) (hγ.const_mul _)

/-- `R(Y) f (g)` is the derivative at `0` of `t ↦ f(g γ(t))` for a curve `γ` in `GL_n(F)` with
`γ(0) = 1` and `γ'(0) = Y`. -/
theorem hasDerivAt_mul_curve {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear n F)
    {γ : ℝ → Langlands.GeneralLinear n F} {Y : Matrix (Fin n) (Fin n) F}
    (hγ : HasDerivAt (fun t => (γ t : Matrix (Fin n) (Fin n) F)) Y 0) (hγ0 : γ 0 = 1) :
    HasDerivAt (fun t => f (g * γ t)) (rightDerivative (matrixModel F n) Y f g) 0 := by
  have h := hasDerivAt_unitsExtension_mul_curve hf g hγ (by simp [hγ0])
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change f (g * γ t) = unitsExtension f ((g : Matrix (Fin n) (Fin n) F) * (γ t : Matrix _ _ F))
  rw [← Units.val_mul, unitsExtension_val]

variable (F) in
/-- The curve `t ↦ exp(t Y)` in `GL_n(F)`. -/
def expCurve (Y : Matrix (Fin n) (Fin n) F) (t : ℝ) : Langlands.GeneralLinear n F :=
  matrixExponentialGL F n (t • Y)

theorem expCurve_val (Y : Matrix (Fin n) (Fin n) F) (t : ℝ) :
    (expCurve F Y t : Matrix (Fin n) (Fin n) F) = NormedSpace.exp (t • Y) :=
  rfl

theorem expCurve_zero (Y : Matrix (Fin n) (Fin n) F) : expCurve F Y 0 = 1 := by
  apply Units.ext
  rw [expCurve_val, zero_smul, NormedSpace.exp_zero, Units.val_one]

theorem hasDerivAt_expCurve (Y : Matrix (Fin n) (Fin n) F) :
    HasDerivAt (fun t => (expCurve F Y t : Matrix (Fin n) (Fin n) F)) Y 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- `R(Y) f (g)` is the derivative at `0` of `t ↦ f(g exp(t Y))`. -/
theorem hasDerivAt_mul_expCurve {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear n F)
    (Y : Matrix (Fin n) (Fin n) F) :
    HasDerivAt (fun t => f (g * expCurve F Y t)) (rightDerivative (matrixModel F n) Y f g) 0 :=
  hasDerivAt_mul_curve hf g (hasDerivAt_expCurve Y) (expCurve_zero Y)

/-- For skew-Hermitian `Y`, the curve `t ↦ exp(t Y)` lies in `K = O(n)` or `U(n)`. -/
theorem expCurve_mem_unitaryCompact {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ skewAdjoint (Matrix (Fin n) (Fin n) F)) (t : ℝ) :
    expCurve F Y t ∈ unitaryCompact F n :=
  NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hY)

/-- The Leibniz rule for right derivatives. -/
theorem rightDerivative_mul {f₁ f₂ : Langlands.GeneralLinear n F → ℂ}
    (hf₁ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₂) (Y : Matrix (Fin n) (Fin n) F)
    (g : Langlands.GeneralLinear n F) :
    rightDerivative (matrixModel F n) Y (f₁ * f₂) g =
      rightDerivative (matrixModel F n) Y f₁ g * f₂ g +
        f₁ g * rightDerivative (matrixModel F n) Y f₂ g := by
  have h₁ := hasDerivAt_mul_expCurve hf₁ g Y
  have h₂ := hasDerivAt_mul_expCurve hf₂ g Y
  have hprod : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (f₁ * f₂) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf₁.prodMk_space hf₂)
  have h := hasDerivAt_mul_expCurve hprod g Y
  have h' := h₁.mul h₂
  simp only [mul_one, expCurve_zero] at h'
  exact h.unique h'

/-- The right derivative of a smooth multiplicative function: `R(Y) χ (g) = χ(g) R(Y) χ (1)`. -/
theorem rightDerivative_of_map_mul {χ : Langlands.GeneralLinear n F → ℂ}
    (hχ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ χ) (hmul : ∀ g h, χ (g * h) = χ g * χ h)
    (Y : Matrix (Fin n) (Fin n) F) (g : Langlands.GeneralLinear n F) :
    rightDerivative (matrixModel F n) Y χ g = χ g * rightDerivative (matrixModel F n) Y χ 1 := by
  have h := rightDerivative_mul_left_of_eq hχ (a := g) (c := χ g) (fun h => hmul g h) Y 1
  rwa [mul_one] at h

/-- **Derivatives in a finite-dimensional space of translates.** Let `V` be a
finite-dimensional space of functions containing `R(exp tY) h` for every `t`, with `h` smooth.
Then `R(Y) h ∈ V`, and for every linear form `Λ` the derivative at `0` of
`t ↦ Λ(R(exp tY) h)` is `Λ(R(Y) h)`. -/
theorem hasDerivAt_linear_translate {h : Langlands.GeneralLinear n F → ℂ}
    (hh : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ h) {V : Submodule ℂ (Langlands.GeneralLinear n F → ℂ)}
    [FiniteDimensional ℂ V] (Y : Matrix (Fin n) (Fin n) F)
    (hV : ∀ t : ℝ, (fun x => h (x * expCurve F Y t)) ∈ V) :
    rightDerivative (matrixModel F n) Y h ∈ V ∧
      ∀ Λ : (Langlands.GeneralLinear n F → ℂ) →ₗ[ℂ] ℂ,
        HasDerivAt (fun t => Λ (fun x => h (x * expCurve F Y t)))
          (Λ (rightDerivative (matrixModel F n) Y h)) 0 := by
  obtain ⟨s, e, he, hint⟩ := exists_interpolation V
  have hexp : ∀ t : ℝ, (fun x => h (x * expCurve F Y t)) = ∑ x ∈ s, h (x * expCurve F Y t) • e x :=
    fun t => hint _ (hV t)
  have hder : ∀ x, HasDerivAt (fun t => h (x * expCurve F Y t))
      (rightDerivative (matrixModel F n) Y h x) 0 := fun x => hasDerivAt_mul_expCurve hh x Y
  have hR : rightDerivative (matrixModel F n) Y h =
      ∑ x ∈ s, rightDerivative (matrixModel F n) Y h x • e x := by
    funext g
    have h1 := hder g
    have h2 : HasDerivAt (fun t => ∑ x ∈ s, h (x * expCurve F Y t) * e x g)
        (∑ x ∈ s, rightDerivative (matrixModel F n) Y h x * e x g) 0 :=
      HasDerivAt.fun_sum fun x _ => (hder x).mul_const _
    have h3 : (fun t => h (g * expCurve F Y t)) =
        fun t => ∑ x ∈ s, h (x * expCurve F Y t) * e x g := by
      funext t
      have := congrFun (hexp t) g
      simpa [Finset.sum_apply] using this
    rw [h3] at h1
    rw [h1.unique h2, Finset.sum_apply]
    simp
  refine ⟨?_, fun Λ => ?_⟩
  · rw [hR]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (he x)
  · have h4 : (fun t => Λ (fun x => h (x * expCurve F Y t))) =
        fun t => ∑ x ∈ s, h (x * expCurve F Y t) * Λ (e x) := by
      funext t
      rw [hexp t, map_sum]
      simp [map_smul]
    rw [h4, hR, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun x _ => (hder x).mul_const _

end Curves

/-! ### Splitting a direction along a block shape -/

section Split

variable {N : ℕ} (B : BlockShape N)

theorem coordinateBlock_index (i : Fin B.length) (a : Fin (B.size i)) :
    B.coordinateBlock (B.index i a) = i := by
  simp [BlockShape.coordinateBlock, BlockShape.index]

/-- The part `L - L^*` of a direction `Y`, `L` the part of `Y` strictly below the diagonal
blocks: a skew-Hermitian matrix with `Y - Y_𝔨` block upper triangular. -/
def compactPart (Y : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun x y =>
    if B.coordinateBlock y < B.coordinateBlock x then Y x y
    else if B.coordinateBlock x < B.coordinateBlock y then -star (Y y x) else 0

theorem compactPart_mem_skewAdjoint (Y : Matrix (Fin N) (Fin N) F) :
    compactPart B Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F) := by
  rw [skewAdjoint.mem_iff]
  ext x y
  simp only [compactPart, Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
  rcases lt_trichotomy (B.coordinateBlock x) (B.coordinateBlock y) with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

theorem blockTriangular_sub_compactPart (Y : Matrix (Fin N) (Fin N) F) :
    (Y - compactPart B Y).BlockTriangular B.coordinateBlock := by
  intro x y h
  simp [compactPart, h]

theorem sub_compactPart_index (Y : Matrix (Fin N) (Fin N) F) (i : Fin B.length)
    (a b : Fin (B.size i)) :
    (Y - compactPart B Y) (B.index i a) (B.index i b) = Y (B.index i a) (B.index i b) := by
  simp [compactPart, coordinateBlock_index]

/-- A matrix block upper triangular for the shape lies in the standard parabolic. -/
theorem mem_parabolic_of_blockTriangular {g : Langlands.GeneralLinear N F}
    (hg : (g : Matrix (Fin N) (Fin N) F).BlockTriangular B.coordinateBlock) :
    g ∈ B.parabolic F := by
  rw [BlockShape.mem_parabolic_iff]
  intro i j a b hji
  apply hg
  rw [coordinateBlock_index, coordinateBlock_index]
  exact hji

theorem expCurve_mem_parabolic {Z : Matrix (Fin N) (Fin N) F}
    (hZ : Z.BlockTriangular B.coordinateBlock) (t : ℝ) :
    expCurve F Z t ∈ B.parabolic F :=
  mem_parabolic_of_blockTriangular B (Matrix.BlockTriangular.exp
    (fun x y h => by simp [Matrix.smul_apply, hZ h]))

/-- The diagonal block `i` of a matrix. -/
def diagBlock (Y : Matrix (Fin N) (Fin N) F) (i : Fin B.length) :
    Matrix (Fin (B.size i)) (Fin (B.size i)) F :=
  Y.submatrix (B.index i) (B.index i)

/-- The Levi projection of `t ↦ exp(t Z)` for `Z` block upper triangular. -/
def leviExpCurve {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock)
    (t : ℝ) : B.Levi F :=
  B.leviProjection F ⟨expCurve F Z t, expCurve_mem_parabolic B hZ t⟩

theorem leviExpCurve_zero {Z : Matrix (Fin N) (Fin N) F}
    (hZ : Z.BlockTriangular B.coordinateBlock) : leviExpCurve B hZ 0 = 1 := by
  have h : (⟨expCurve F Z 0, expCurve_mem_parabolic B hZ 0⟩ : B.parabolic F) = 1 :=
    Subtype.ext (expCurve_zero Z)
  rw [leviExpCurve, h, map_one]

theorem hasDerivAt_leviExpCurve {Z : Matrix (Fin N) (Fin N) F}
    (hZ : Z.BlockTriangular B.coordinateBlock) (i : Fin B.length) :
    HasDerivAt (fun t => (leviExpCurve B hZ t i : Matrix (Fin (B.size i)) (Fin (B.size i)) F))
      (diagBlock B Z i) 0 := by
  let E : Matrix (Fin N) (Fin N) F →ₗ[ℝ] Matrix (Fin (B.size i)) (Fin (B.size i)) F :=
    { toFun := fun A => diagBlock B A i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := (LinearMap.toContinuousLinearMap E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_expCurve Z)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  ext a b
  rfl

end Split

/-! ### Derivatives of sums of products on the block Levi -/

section Levi

variable {N : ℕ} {B : BlockShape N}

/-- The product rule for `t ↦ ∏ i, w_i(m_i μ_i(t))` along a curve `μ` in the Levi. -/
theorem hasDerivAt_prodFun_mul_curve
    {w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ}
    (hw : ∀ i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w i)) (m : B.Levi F)
    {μ : ℝ → B.Levi F} {Y : ∀ i : Fin B.length, Matrix (Fin (B.size i)) (Fin (B.size i)) F}
    (hμ : ∀ i, HasDerivAt (fun t => (μ t i : Matrix (Fin (B.size i)) (Fin (B.size i)) F))
      (Y i) 0) (hμ0 : μ 0 = 1) :
    HasDerivAt (fun t => prodFun w (m * μ t))
      (∑ i, (∏ j ∈ Finset.univ.erase i, w j (m j)) *
        rightDerivative (matrixModel F (B.size i)) (Y i) (w i) (m i)) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
    (f := fun i t => w i (m i * μ t i)) fun i _ =>
      hasDerivAt_mul_curve (hw i) (m i) (hμ i) (congrFun hμ0 i)
  simp only [hμ0, Pi.one_apply, mul_one, smul_eq_mul] at h
  exact h

/-- **Product rule on the block Levi.** For `φ` in the span of products of smooth functions and
linear maps `D_i` agreeing with `R(Y_i)` on the factors, the derivative at `0` of
`t ↦ φ(m μ(t))` is `∑_i (D_i applied in the variable i) φ (m)`. -/
theorem hasDerivAt_leviSpan_mul_curve
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v)
    {Y : ∀ i : Fin B.length, Matrix (Fin (B.size i)) (Fin (B.size i)) F}
    {D : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hD : ∀ i, ∀ v ∈ U i, D i v = rightDerivative (matrixModel F (B.size i)) (Y i) v)
    {μ : ℝ → B.Levi F}
    (hμ : ∀ i, HasDerivAt (fun t => (μ t i : Matrix (Fin (B.size i)) (Fin (B.size i)) F))
      (Y i) 0) (hμ0 : μ 0 = 1) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) (m : B.Levi F) :
    HasDerivAt (fun t => φ (m * μ t)) (∑ i, coordApply i (D i) φ m) 0 := by
  classical
  revert m
  refine leviSpan_induction (p := fun φ => ∀ m : B.Levi F,
    HasDerivAt (fun t => φ (m * μ t)) (∑ i, coordApply i (D i) φ m) 0)
    (fun w hw m => ?_) (fun m => ?_) (fun φ ψ hφ hψ m => ?_) (fun c φ hφ m => ?_) hφ
  · have h := hasDerivAt_prodFun_mul_curve (fun i => hU i _ (hw i)) m hμ hμ0
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordApply_prodFun, prodFun]
    have hfun : (fun j => Function.update w i (D i (w i)) j (m j)) =
        Function.update (fun j => w j (m j)) i (D i (w i) (m i)) := by
      funext j
      exact Function.apply_update (fun j (u : Langlands.GeneralLinear (B.size j) F → ℂ) =>
        u (m j)) w i (D i (w i)) j
    change ∏ j, (fun j => Function.update w i (D i (w i)) j (m j)) j = _
    rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), hD i _ (hw i),
      Finset.sdiff_singleton_eq_erase, mul_comm]
  · simp only [map_zero, Pi.zero_apply, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  · simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
    exact (hφ m).add (hψ m)
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (hφ m).const_mul c

/-- `⊗_i L_i` commutes on `leviSpan U` with an operator in the variable `i` when `L_i`
intertwines it on `U_i`. -/
theorem tensorOp_coordApply
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)} (i : Fin B.length)
    {D D' : (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (h : ∀ v ∈ U i, L i (D v) = D' (L i v)) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L (coordApply i D φ) = coordApply i D' (tensorOp L φ) := by
  classical
  refine leviSpan_induction (p := fun φ => tensorOp L (coordApply i D φ) =
    coordApply i D' (tensorOp L φ)) (fun w hw => ?_) ?_ (fun φ ψ hφ hψ => ?_)
    (fun c φ hφ => ?_) hφ
  · rw [coordApply_prodFun, tensorOp_prodFun, tensorOp_prodFun, coordApply_prodFun]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact h _ (hw _)
    · simp only [Function.update_of_ne hj]
  · simp only [map_zero]
  · simp only [map_add, hφ, hψ]
  · simp only [map_smul, hφ]

end Levi

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
