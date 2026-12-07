import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotient
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential

/-!
# Right derivatives along exponential curves in the compact block Levi

For `F = ℝ` or `ℂ`, the right derivative `R(X) f(y)` of a smooth function on `GL_N(F)` is the
derivative at `0` of `t ↦ f(y exp(tX))`. Consequently iterated right derivatives along directions
whose exponential curves stay in a set `S` depend only on the values of the function on `S`. For
a block shape `B`, the exponential curves of skew-Hermitian matrices of one diagonal block stay in
the compact block Levi `K_M = ∏_i K_{N_i}`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### The curve formula -/

/-- The derivative of a smooth function along a curve of `GL_N(F)` whose velocity at `t₀` is
`γ(t₀) X` is the right derivative `R(X) f(γ(t₀))`. -/
theorem hasDerivAt_comp_of_hasDerivAt_val {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) {γ : ℝ → Langlands.GeneralLinear N F}
    {t₀ : ℝ} {X : Matrix (Fin N) (Fin N) F}
    (hγ : HasDerivAt (fun t => ((γ t : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F))
      ((γ t₀ : Matrix (Fin N) (Fin N) F) * X) t₀) :
    HasDerivAt (fun t => f (γ t)) (rightDerivative (matrixModel F N) X f (γ t₀)) t₀ := by
  have h1 := (differentiableAt_unitsExtension hf (Units.isUnit (γ t₀))).hasFDerivAt.comp_hasDerivAt
    t₀ hγ
  rw [rightDerivative_eq_fderiv hf]
  have hfun : (fun t => f (γ t)) =
      (unitsExtension f) ∘ fun t => ((γ t : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F) := by
    funext t
    simp only [Function.comp_apply, unitsExtension_val]
  rw [hfun]
  exact h1

variable (F) in
/-- The exponential curve `t ↦ exp(tX)` in `GL_N(F)`. -/
def expCurve (X : Matrix (Fin N) (Fin N) F) (t : ℝ) : Langlands.GeneralLinear N F :=
  Langlands.LinearLieGroup.expUnit (Matrix (Fin N) (Fin N) F) (t • X)

theorem coe_expCurve (X : Matrix (Fin N) (Fin N) F) (t : ℝ) :
    ((expCurve F X t : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      NormedSpace.exp (t • X) :=
  rfl

theorem expCurve_zero (X : Matrix (Fin N) (Fin N) F) : expCurve F X 0 = 1 := by
  apply Units.ext
  rw [coe_expCurve, zero_smul, NormedSpace.exp_zero, Units.val_one]

theorem hasDerivAt_mul_expCurve (y : Langlands.GeneralLinear N F)
    (X : Matrix (Fin N) (Fin N) F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((y * expCurve F X u : Langlands.GeneralLinear N F) :
        Matrix (Fin N) (Fin N) F))
      (((y * expCurve F X t : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) * X) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).const_mul (y : Matrix (Fin N) (Fin N) F)
  simp only [Units.val_mul, coe_expCurve, mul_assoc]
  exact h

/-- `t ↦ f(y exp(tX))` has derivative `R(X) f(y exp(tX))` at every `t`. -/
theorem hasDerivAt_apply_mul_expCurve {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (y : Langlands.GeneralLinear N F)
    (X : Matrix (Fin N) (Fin N) F) (t : ℝ) :
    HasDerivAt (fun u => f (y * expCurve F X u))
      (rightDerivative (matrixModel F N) X f (y * expCurve F X t)) t :=
  hasDerivAt_comp_of_hasDerivAt_val hf (hasDerivAt_mul_expCurve y X t)

/-- The curve formula: `R(X) f(y)` is the derivative at `0` of `t ↦ f(y exp(tX))`. -/
theorem rightDerivative_eq_deriv {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (y : Langlands.GeneralLinear N F)
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f y = deriv (fun u => f (y * expCurve F X u)) 0 := by
  have h := hasDerivAt_apply_mul_expCurve hf y X 0
  rw [expCurve_zero, mul_one] at h
  exact h.deriv.symm

/-! ### Locality -/

/-- Iterated right derivatives along directions whose exponential curves from points of `S` stay
in `S` only depend on the values on `S`. -/
theorem iteratedRightDerivative_eqOn {S : Set (Langlands.GeneralLinear N F)}
    {W : Set (Matrix (Fin N) (Fin N) F)}
    (hS : ∀ y ∈ S, ∀ X ∈ W, ∀ t : ℝ, y * expCurve F X t ∈ S)
    {f₁ f₂ : Langlands.GeneralLinear N F → ℂ} (hf₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₂) (h : Set.EqOn f₁ f₂ S) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ Xs, X ∈ W) →
      Set.EqOn (iteratedRightDerivative F Xs f₁) (iteratedRightDerivative F Xs f₂) S
  | [], _ => h
  | X :: Xs, hX => by
    intro y hy
    have ih := iteratedRightDerivative_eqOn hS hf₁ hf₂ h Xs
      (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
    change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f₁) y =
      rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f₂) y
    rw [rightDerivative_eq_deriv (contMDiff_iteratedRightDerivative hf₁ Xs),
      rightDerivative_eq_deriv (contMDiff_iteratedRightDerivative hf₂ Xs)]
    congr 1
    funext u
    exact ih (hS y hy X (hX X List.mem_cons_self) u)

/-! ### The compact block Levi -/

variable (F) in
/-- The compact block Levi `K_M`: the block diagonal matrices with unitary diagonal blocks. -/
def compactLevi (B : BlockShape N) : Set (Langlands.GeneralLinear N F) :=
  Set.range fun k : (∀ i, unitaryCompact F (B.size i)) =>
    B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F)

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem expCurve_mem_unitaryCompact {n : ℕ} {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y.conjTranspose = -Y) (t : ℝ) : expCurve F Y t ∈ unitaryCompact F n := by
  change NormedSpace.exp (t • Y) ∈ Matrix.unitaryGroup (Fin n) F
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, Matrix.star_eq_conjTranspose, hY, star_trivial, smul_neg]

theorem leviEmbedding_val (B : BlockShape N) (m : B.Levi F) :
    ((B.leviEmbedding F m : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) =
      Matrix.reindex B.indexEquiv B.indexEquiv
        (Matrix.blockDiagonal' fun i => (m i : Matrix (Fin (B.size i)) (Fin (B.size i)) F)) :=
  rfl

/-- The exponential curve of a matrix of one diagonal block is the block embedding of the
exponential curve of the block. -/
theorem expCurve_blockLieEmbedding (B : BlockShape N) (l : Fin B.length)
    (Y : Matrix (Fin (B.size l)) (Fin (B.size l)) F) (t : ℝ) :
    expCurve F (blockLieEmbedding B l Y) t =
      B.leviEmbedding F (Pi.mulSingle (M := fun i => Langlands.GeneralLinear (B.size i) F) l
        (expCurve F Y t)) := by
  apply Units.ext
  rw [coe_expCurve, leviEmbedding_val]
  have h1 : t • blockLieEmbedding B l Y =
      Matrix.reindexAlgEquiv ℝ F B.indexEquiv
        (Matrix.blockDiagonal' (Pi.single (M := fun i => Matrix (Fin (B.size i))
          (Fin (B.size i)) F) l (t • Y))) := by
    rw [Matrix.coe_reindexAlgEquiv, Pi.single_smul, Matrix.blockDiagonal'_smul]
    rfl
  rw [h1, ← NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ F B.indexEquiv)
    (continuous_id.matrix_reindex _ _), Matrix.exp_blockDiagonal', Matrix.coe_reindexAlgEquiv]
  congr 2
  funext i
  rw [Pi.coe_exp]
  by_cases hi : i = l
  · subst hi
    simp only [Pi.single_eq_same, Pi.mulSingle_eq_same, coe_expCurve]
  · rw [Pi.single_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, NormedSpace.exp_zero, Units.val_one]

/-- The block directions of `K_M`: skew-Hermitian matrices of one diagonal block. -/
def compactLeviDirections (B : BlockShape N) : Set (Matrix (Fin N) (Fin N) F) :=
  {X | ∃ (l : Fin B.length) (Y : Matrix (Fin (B.size l)) (Fin (B.size l)) F),
    Y.conjTranspose = -Y ∧ X = blockLieEmbedding B l Y}

/-- The exponential curves of the block directions stay in `K_M`. -/
theorem mul_expCurve_mem_compactLevi (B : BlockShape N) {y : Langlands.GeneralLinear N F}
    (hy : y ∈ compactLevi F B) {X : Matrix (Fin N) (Fin N) F} (hX : X ∈ compactLeviDirections B)
    (t : ℝ) : y * expCurve F X t ∈ compactLevi F B := by
  obtain ⟨k, rfl⟩ := hy
  obtain ⟨l, Y, hY, rfl⟩ := hX
  rw [expCurve_blockLieEmbedding, ← map_mul]
  let k' : ∀ i, unitaryCompact F (B.size i) := fun i =>
    ⟨(k i : Langlands.GeneralLinear (B.size i) F) *
      Pi.mulSingle (M := fun i => Langlands.GeneralLinear (B.size i) F) l (expCurve F Y t) i,
      (unitaryCompact F (B.size i)).mul_mem (k i).2 (by
        by_cases hi : i = l
        · subst hi
          rw [Pi.mulSingle_eq_same]
          exact expCurve_mem_unitaryCompact hY t
        · rw [Pi.mulSingle_eq_of_ne hi]
          exact (unitaryCompact F (B.size i)).one_mem)⟩
  exact ⟨k', rfl⟩

/-- Iterated right derivatives along block directions at points of `K_M` only depend on the
values on `K_M`. -/
theorem iteratedRightDerivative_eqOn_compactLevi (B : BlockShape N)
    {f₁ f₂ : Langlands.GeneralLinear N F → ℂ} (hf₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₂) (h : Set.EqOn f₁ f₂ (compactLevi F B))
    (Xs : List (Matrix (Fin N) (Fin N) F)) (hXs : ∀ X ∈ Xs, X ∈ compactLeviDirections B) :
    Set.EqOn (iteratedRightDerivative F Xs f₁) (iteratedRightDerivative F Xs f₂)
      (compactLevi F B) :=
  iteratedRightDerivative_eqOn (fun _ hy _ hX t => mul_expCurve_mem_compactLevi B hy hX t)
    hf₁ hf₂ h Xs hXs

end Langlands.NormalizedIntertwining.Archimedean
